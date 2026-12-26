import Arm64.CC2Lean
import Arm64.Machine.Image
import Arm64.Machine.Exec
/-!
What it means that a compiled function meets its contract when it is called by the rules of the
procedure call standard for the Arm 64-bit architecture (AAPCS64), for integers and pointers. The model has no
floating point or vector registers.

Every claim about compiled code in this project is a `MeetsContract`. It reads: take any intended
input, put it at any addresses that `Fits` allows, start in any state that `Entry` allows. Then the
machine runs without a fault to the return address in a finite number of steps, and `Exit` holds.

The machine has only the memory that belongs to the call: the image, the stack and the regions of
the contract. Any other access is a fault, so a proof also shows that there is none.
-/
namespace Arm64.Machine
open CC2Lean

/-! ### Interface of a function -/

/-- A parameter, in the order of the C declaration. -/
inductive Param where
  /-- Integer of 1, 2, 4 or 8 bytes. -/
  | int (bytes : Nat) (signed : Bool)
  /-- Pointer to a byte region. A region that is not `writable` must be left as it was. -/
  | region (writable : Bool)
  deriving Repr, DecidableEq, Inhabited

/-- Everything about the function that is not its code or its contract. -/
structure Signature where
  params : List Param
  /-- Size and signedness of the result, `none` for `void`. -/
  result : Option (Nat × Bool)
  /-- Bytes below the entry SP that the function may use, its callees included. -/
  stack : Nat
  deriving Repr, DecidableEq, Inhabited

/-- The low `n` bytes, zero-extended. -/
def low (n : Nat) (w : Word) : Word := (w.setWidth (8 * n)).setWidth 64

/-- One argument in its place. Slots 0 to 7 are x0 to x7, slot `8 + j` is the 8 bytes at `sp + 8 * j`. Only the low
`bytes` bytes belong to the argument. AAPCS64 leaves the others unspecified, in a register and on the stack. -/
structure Slot where
  idx : Nat
  bytes : Nat
  val : Word
  deriving Repr, DecidableEq, Inhabited

/-- Where the arguments go: each one takes the next slot, whatever its width. `k` is the next free slot. Integers
come from the scalars of the contract input, pointers from the addresses of the regions. -/
def place : List Param → List (BitVec 64) → List Word → Nat → List Slot
  | .int n _ :: ps, v :: vs, as, k => ⟨k, n, v⟩ :: place ps vs as (k + 1)
  | .region _ :: ps, vs, a :: as, k => ⟨k, 8, a⟩ :: place ps vs as (k + 1)
  | _, _, _, _ => []

/-- Bytes of arguments on the stack. -/
def Signature.argBytes (g : Signature) : Nat := 8 * (g.params.length - 8)

/-- `f(u32, u64, u8, region)`: no pairs, no padding. -/
example : place [.int 4 false, .int 8 false, .int 1 false, .region true] [1, 0x300000002, 4] [5] 0 =
    [⟨0, 4, 1⟩, ⟨1, 8, 0x300000002⟩, ⟨2, 1, 4⟩, ⟨3, 8, 5⟩] := by decide

/-! ### Addresses chosen by the caller -/

structure Layout where
  /-- Address of each region, in the order of the parameters. -/
  addrs : List Word
  /-- SP at entry. -/
  sp : Word
  /-- Return address. -/
  ret : Word
  deriving Repr, DecidableEq, Inhabited

/-- First address and size. -/
abbrev Range := Nat × Nat

def Range.has (g : Range) (a : Nat) : Prop := g.1 ≤ a ∧ a < g.1 + g.2
instance (g : Range) (a : Nat) : Decidable (g.has a) := inferInstanceAs (Decidable (_ ∧ _))

/-- No common address. An empty range has none. -/
def Range.apart (g h : Range) : Prop := g.1 + g.2 ≤ h.1 ∨ h.1 + h.2 ≤ g.1 ∨ g.2 = 0 ∨ h.2 = 0
instance (g h : Range) : Decidable (g.apart h) := inferInstanceAs (Decidable (_ ∨ _))

def Chunk.range (c : Chunk) : Range := (c.base.toNat, c.size)

/-- The regions of the contract. -/
def Layout.regions (l : Layout) (i : In) : List Range :=
  List.zipWith (fun a bs => (a.toNat, bs.length)) l.addrs i.regions

/-- The stack of the call: `g.stack` bytes below SP and the arguments from SP on. -/
def Layout.stack (l : Layout) (g : Signature) : Range := (l.sp.toNat - g.stack, g.stack + g.argBytes)

/-- All memory of the call. -/
def ranges (img : Image) (g : Signature) (i : In) (l : Layout) : List Range :=
  img.code.map Chunk.range ++ img.data.map Chunk.range ++ l.stack g :: l.regions i

/-- One scalar per integer parameter, zero-extended from its declared width as `CC2Lean.In` says,
and one region per pointer. -/
def typed : List Param → List (BitVec 64) → List (List Byte) → Bool
  | [], [], [] => true
  | .int n _ :: ps, v :: vs, rs => decide (v.toNat < 2 ^ (8 * n)) && typed ps vs rs
  | .region _ :: ps, vs, _ :: rs => typed ps vs rs
  | _, _, _ => false

/-- The conditions on input and addresses. All are standard duties of a caller. -/
structure Fits (img : Image) (g : Signature) (i : In) (l : Layout) : Prop where
  /-- The input has the types of the parameters. -/
  typed : typed g.params i.scalars i.regions = true
  /-- Every region has an address. -/
  addrs : l.addrs.length = i.regions.length
  /-- No pointer is null, that of an empty region included. Any alignment is allowed. -/
  nonnull : 0 ∉ l.addrs
  /-- SP is a multiple of 16, as AAPCS64 asks at a call. -/
  aligned : l.sp.toNat % 16 = 0
  /-- There is room for the stack that the function needs. -/
  room : g.stack ≤ l.sp.toNat
  /-- No range reaches the end of the address space, so none wraps. -/
  bounded : ∀ r ∈ ranges img g i l, r.1 + r.2 < 2 ^ 64
  /-- Image, stack and regions have no address in common, and neither have two regions. -/
  apart : (ranges img g i l).Pairwise Range.apart
  /-- The return address is a multiple of 4 outside all of these. -/
  ret : l.ret.toNat % 4 = 0 ∧ ∀ r ∈ ranges img g i l, ¬ r.has l.ret.toNat

instance (img g i l) : Decidable (Fits img g i l) :=
  decidable_of_iff
    (typed g.params i.scalars i.regions = true ∧ l.addrs.length = i.regions.length ∧
      0 ∉ l.addrs ∧ l.sp.toNat % 16 = 0 ∧ g.stack ≤ l.sp.toNat ∧
      (∀ r ∈ ranges img g i l, r.1 + r.2 < 2 ^ 64) ∧ (ranges img g i l).Pairwise Range.apart ∧
      l.ret.toNat % 4 = 0 ∧ ∀ r ∈ ranges img g i l, ¬ r.has l.ret.toNat)
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩,
     fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The machine during the call. Code and constants of the image can be read and executed, all
other memory of the call can be read and written, and nothing else is there. -/
def callConfig (img : Image) (g : Signature) (i : In) (l : Layout) : Config where
  regions :=
    img.code.map (fun c => ⟨c.base, c.size, .rom⟩) ++ img.data.map (fun c => ⟨c.base, c.size, .ram⟩) ++
    ⟨BitVec.ofNat 64 (l.stack g).1, (l.stack g).2, .ram⟩ ::
    List.zipWith (fun a bs => ⟨a, bs.length, .ram⟩) l.addrs i.regions
  rom := img.rom

/-! ### Entry -/

/-- An argument is in its place. The bits above its width can be anything. -/
def holds (s : State) (sp : Word) (w : Slot) : Prop :=
  low w.bytes (if h : w.idx < 8 then s.r ⟨w.idx, by omega⟩ else s.mem.read .x (sp + BitVec.ofNat 64 (8 * (w.idx - 8)))) =
    low w.bytes w.val

/-- `bs` is in memory from `a` on. -/
def bytesAt (m : Mem) (a : Word) (bs : List Byte) : Prop :=
  ∀ j (h : j < bs.length), m (a + BitVec.ofNat 64 j) = bs[j]

/-- The state in which the function starts. Whatever is not named here can be anything: the other
registers, the high bits of small arguments, the flags, the stack below SP and the exclusive monitor. -/
structure Entry (img : Image) (g : Signature) (i : In) (l : Layout) (s : State) : Prop where
  /-- At the first instruction of the function. -/
  pc : s.pc = img.entry
  sp : s.r 31 = l.sp
  lr : s.r 30 = l.ret
  /-- The arguments are in x0 to x7 and on the stack. -/
  args : ∀ w ∈ place g.params i.scalars l.addrs 0, holds s l.sp w
  /-- The regions hold the bytes of the input. -/
  regions : ∀ x ∈ l.addrs.zip i.regions, bytesAt s.mem x.1 x.2
  /-- Writable data of the image has the initial values of the ELF. -/
  data : ∀ c ∈ img.data, ∀ j < c.size, s.mem (c.base + BitVec.ofNat 64 j) = c.byte j

/-! ### Exit -/

/-- The result as the contract sees it: the low bits of x0, 0 for `void`. The bits of x0 above
the width of the result are unspecified, so nothing is claimed about them. -/
def resultOf (res : Option (Nat × Bool)) (s : State) : BitVec 64 :=
  match res with
  | none => 0
  | some (n, _) => low n (s.r 0)

/-- The outcome as the contract sees it. -/
def outcome (g : Signature) (i : In) (l : Layout) (s : State) : Out where
  ret := resultOf g.result s
  regions := List.zipWith (fun a bs => (List.range bs.length).map fun j => s.mem (a + BitVec.ofNat 64 j))
    l.addrs i.regions

/-- Regions behind the pointers that are declared writable. -/
def writable : List Param → List Range → List Range
  | .region w :: ps, r :: rs => if w then r :: writable ps rs else writable ps rs
  | .int _ _ :: ps, rs => writable ps rs
  | _, _ => []

/-- The memory that a call may change: the writable regions, its stack with the argument words
(AAPCS64 gives them to the callee) and the writable data of the image. -/
def mayChange (img : Image) (g : Signature) (i : In) (l : Layout) : List Range :=
  img.data.map Chunk.range ++ l.stack g :: writable g.params (l.regions i)

/-- What holds when the function has returned. `s` is the entry state, `s'` the final one.
The flags, x0 to x18 and x30 can hold anything. An exclusive monitor may be left open, which only lets a later
store-exclusive succeed or fail, and the standard says nothing about it. -/
structure Exit (img : Image) (g : Signature) (c : Contract) (i : In) (l : Layout) (s s' : State) : Prop where
  /-- At the return address. -/
  pc : s'.pc = l.ret
  /-- SP and x19 to x29 are as at entry. -/
  saved : ∀ k : Reg, 19 ≤ k.val ∧ k.val ≤ 29 ∨ k.val = 31 → s'.r k = s.r k
  /-- The contract holds between the input and the outcome. -/
  post : c.post i (outcome g i l s') = true
  /-- All memory that the call may not change is as at entry. -/
  frame : ∀ a : Word, (∀ r ∈ mayChange img g i l, ¬ r.has a.toNat) → s'.mem a = s.mem a

/-! ### The claim -/

/-- The code of `img` meets contract `c` as a function with interface `g`: for every intended input,
all addresses and every entry state it returns after finitely many steps, without a fault, an
unsupported instruction or a system call on the way (`run` gives `done` in no other case). -/
def MeetsContract (img : Image) (g : Signature) (c : Contract) : Prop :=
  ∀ (i : In) (l : Layout) (s : State), c.pre i = true → Fits img g i l → Entry img g i l s →
    ∃ n s', run (callConfig img g i l) l.ret n s = .done s' ∧ Exit img g c i l s s'

/-! ### The entry conditions can be met

A `MeetsContract` says nothing about inputs for which `Fits` and `Entry` fail. `entryState` is a
state that meets `Entry` whenever `Fits` holds, and `Fits` is decidable, so one evaluation per
function shows that its theorem is not empty (`Callable`). The replay starts from the same state. -/

/-- `bs` at `a`, the rest as in `m`. -/
def putBytes (a : Word) (bs : List Byte) (m : Mem) : Mem := fun x =>
  if h : (x - a).toNat < bs.length then bs[(x - a).toNat] else m x

/-- `old` with the low `n` bytes of `v`. -/
def fill (n : Nat) (v old : Word) : Word := ((old >>> (8 * n)) <<< (8 * n)) ||| low n v

/-- Slots in registers. Bits that belong to no argument stay as in `r`. -/
def putRegs (ws : List Slot) (r : Reg → Word) : Reg → Word :=
  ws.foldr (fun w q => if h : w.idx < 8 then upd q ⟨w.idx, by omega⟩ (fill w.bytes w.val (r ⟨w.idx, by omega⟩)) else q) r

/-- Address of a slot on the stack. -/
def slotAddr (sp : Word) (k : Nat) : Word := sp + BitVec.ofNat 64 (8 * (k - 8))

/-- Slots on the stack. Bytes that belong to no argument stay as in `m`. -/
def putStack (sp : Word) (ws : List Slot) (m : Mem) : Mem :=
  ws.foldr (fun w q => if w.idx < 8 then q else
    Mem.write q .x (slotAddr sp w.idx) (fill w.bytes w.val (m.read .x (slotAddr sp w.idx)))) m

/-- The entry state with `r` and `m` where the convention says nothing. -/
def entryState (img : Image) (g : Signature) (i : In) (l : Layout) (r : Reg → Word) (f : Flags) (m : Mem) : State where
  r := putRegs (place g.params i.scalars l.addrs 0) (upd (upd r 31 l.sp) 30 l.ret)
  pc := img.entry
  f := f
  mem := (l.addrs.zip i.regions).foldr (fun x m => putBytes x.1 x.2 m)
    (putStack l.sp (place g.params i.scalars l.addrs 0) (chunkMem img.data m))

/-- Some intended input can be put into memory together with the image and the stack. -/
def Callable (img : Image) (g : Signature) (c : Contract) : Prop :=
  ∃ i l, c.pre i = true ∧ Fits img g i l

end Arm64.Machine
