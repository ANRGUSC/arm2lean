import Std

/-!
Executable AArch64 subset for the linked scalar-return benchmarks.
W0–W2 are supplied, the remaining registers start at zero. RET X30
ends observation. V registers retain the two low S lanes.
-/
namespace A64

abbrev W := BitVec 32
abbrev X := BitVec 64
abbrev V := W × W

def bits (a lo width : Nat) := (a >>> lo) % (1 <<< width)
def field (a : W) (lo width : Nat) (signed : Bool := false) : W :=
  let part := a.extractLsb' lo width
  if signed then part.signExtend 32 else part.zeroExtend 32

/-- Flags in predicate form, indexed by condition code. -/
abbrev Flags := Nat → Bool

def nzcv (n z c v : Bool) : Flags := fun k =>
  match k with
  | 0 => z | 1 => !z | 2 => c | 3 => !c
  | 4 => n | 5 => !n | 6 => v | 7 => !v
  | 8 => c && !z | 9 => !c || z
  | 10 => n == v | 11 => n != v
  | 12 => n == v && !z | 13 => n != v || z
  | _ => true

def literal (f : Nat) : Flags :=
  nzcv (f.testBit 3) (f.testBit 2) (f.testBit 1) (f.testBit 0)

def compareFlags (a b : W) : Flags := fun k =>
  match k with
  | 0 => a == b | 1 => a != b | 2 => b.ule a | 3 => a.ult b
  | 4 => (a - b).slt 0 | 5 => !((a - b).slt 0)
  | 6 => a.ssubOverflow b | 7 => !(a.ssubOverflow b)
  | 8 => b.ult a | 9 => a.ule b
  | 10 => b.sle a | 11 => a.slt b
  | 12 => b.slt a | 13 => a.sle b
  | _ => true

def addFlags (a b : W) : Flags := fun k =>
  if k == 8 then (-b).ult a && (b != 0) else
  nzcv ((a + b).slt 0) (a + b == 0) (a.uaddOverflow b) (a.saddOverflow b) k

def logicalFlags (v : W) : Flags := fun k =>
  if k == 1 then v != 0 else nzcv (v.slt 0) (v == 0) false false k

structure State where
  w : Nat → W
  x : Nat → X
  -- Preserve provenance for the supported PC-relative pool loads.
  addr : Nat → Option X
  vec : Nat → V
  flags : Flags

def initial (a b c : W) : State :=
  let regs := fun i : Nat => if i == 0 then a else if i == 1 then b else if i == 2 then c else 0
  ⟨regs, fun i => (regs i).zeroExtend 64, fun _ => none, fun _ => (0, 0), literal 0⟩

def update {α : Type} (f : Nat → α) (i : Nat) (v : α) : Nat → α :=
  fun j => if j == i then v else f j

def State.setW (s : State) (d : Nat) (val : W) : State :=
  if d == 31 then s else
  { s with addr := update s.addr d none, w := update s.w d val, x := update s.x d (val.zeroExtend 64) }

def State.setX (s : State) (d : Nat) (val : X) : State :=
  if d == 31 then s else
  { s with addr := update s.addr d none, w := update s.w d (val.extractLsb' 0 32), x := update s.x d val }

def State.setAddr (s : State) (d : Nat) (val : X) : State :=
  if d == 31 then s else
  { s.setX d val with addr := update s.addr d (some val) }

def State.setV (s : State) (d : Nat) (val : V) : State :=
  { s with vec := update s.vec d val }

inductive Step where
  | next (s : State)
  | checked (ok : Bool) (s : State)
  | branch (taken : Bool) (offset : Nat)
  | ret
  | fault

def shifted (a : W) (kind amt : Nat) : W :=
  if amt == 0 then a else
  match kind with
  | 0 => a <<< amt
  | 1 => a >>> amt
  | 2 => a.sshiftRight amt
  | _ => a.rotateRight amt

def arith (s : State) (d : Nat) (a b : W) (sub flags neg : Bool) : Step :=
  let v := if sub then (if neg then -b else a - b) else a + b
  let s' := if flags then { s with flags := if sub then compareFlags a b else addFlags a b } else s
  .next (s'.setW d v)

def logic (s : State) (d n op : Nat) (b : W) : Step :=
  let a := s.w n
  let v := match op with
    | 1 => if n == 31 then b else a ||| b
    | 2 => a ^^^ b
    | _ => a &&& b
  let s' := if op == 3 then { s with flags := logicalFlags v } else s
  .next (s'.setW d v)

def insertBits (old part : W) (start width : Nat) : W :=
  let mask := ((1 <<< width) - 1 : Nat) <<< start
  (old &&& BitVec.ofNat 32 (0xffffffff - mask)) ||| part

def bitfield (s : State) (d n op r hi : Nat) : Step :=
  let a := s.w n
  let left := if r > hi then 32 - r else 0
  let lo := if r > hi then 0 else r
  let width := hi + 1 - lo
  let part := field a lo width (op == 0)
  let part := if left == 0 then part else part <<< left
  let val :=
    if op == 1 then insertBits (s.w d) part left width
    else if hi == 31 then (if op == 0 then a.sshiftRight r else a >>> r)
    else if op == 2 && hi + 1 == r then a <<< left
    else if op == 0 && r == 0 && (hi == 7 || hi == 15) then part <<< 0
    else part
  .next (s.setW d val)

def select (s : State) (d n m cond : Nat) (inv inc : Bool) : Step :=
  let a := s.w n
  let b := s.w m
  let alt := if inv then (if inc then -b else ~~~b) else if inc then b + 1 else b
  -- CSET, CINC, CNEG and CSETM invert the condition.
  let val :=
    if n == m && cond < 14 && (inc || (inv && n == 31)) then
      if s.flags (cond ^^^ 1) then (if inv && !inc then 0xffffffff else alt) else a
    else if s.flags cond then a else alt
  .next (s.setW d val)

def rev (a : W) : W :=
  (field a 0 8 <<< 24) ||| (field a 8 8 <<< 16) |||
  (field a 16 8 <<< 8) ||| (field a 24 8 <<< 0)

def laneShift (a count : W) : W :=
  let k := count.toNat % 256
  if k < 128 then a <<< k else a >>> (256 - k)

def maskIf (p : Bool) : W := if p then 0xffffffff else 0

def merge (old a mask : W) : W := old ^^^ ((old ^^^ a) &&& mask)

def vector (s : State) (word d n m : Nat) : Step :=
  let a := s.vec n
  let b := s.vec m
  let out := fun v => Step.next (s.setV d v)
  let dup := fun v => out (v, v)
  let op := word &&& 0xfffffc00
  if op == 0x0e040c00 then dup (s.w n)
  else if op == 0x0e0c0400 then dup a.2
  else if op == 0x4e041c00 then out (s.w n, (s.vec d).2)
  else if op == 0x0ea00800 then out (a.2, a.1)
  else if op == 0x0ea0a800 then out (maskIf (a.1.slt 0), maskIf (a.2.slt 0))
  else if word &&& 0xffe0fc00 == 0x0f200400 then
    let k := 64 - bits word 16 6
    out (a.1.sshiftRight k, a.2.sshiftRight k)
  else if word &&& 0xfff89c00 == 0x0f000400 then
    let imm := bits word 16 3 * 32 + n
    dup (BitVec.ofNat 32 (imm <<< (8 * bits word 13 2)))
  else if word &&& 0xfff8fc00 == 0x2f00e400 then
    let imm := bits word 16 3 * 32 + n
    let expand := fun i => BitVec.ofNat 32
      (255 * (bits imm i 1 + bits imm (i+1) 1 * 256 +
       bits imm (i+2) 1 * 65536 + bits imm (i+3) 1 * 16777216))
    out (expand 0, expand 4)
  else
    let both := fun (f : W → W → W) => out (f a.1 b.1, f a.2 b.2)
    let old := s.vec d
    let blend := fun (f : W → W) => out (merge old.1 a.1 (f b.1), merge old.2 a.2 (f b.2))
    let code := word &&& 0xffe0fc00
    if code == 0x0e201c00 then both (· &&& ·)
    else if code == 0x0e601c00 then both fun x y => x &&& (~~~y)
    else if code == 0x0ea01c00 then both (· ||| ·)
    else if code == 0x0ea08400 then both (· + ·)
    else if code == 0x2ea08400 then both (· - ·)
    else if code == 0x0ea09c00 then both (· * ·)
    else if code == 0x0ea03400 then both fun x y => maskIf (y.slt x)
    else if code == 0x2ea03400 then both fun x y => maskIf (y.ult x)
    else if code == 0x2ea04400 then
      match b with
      | (lo, hi) => out (laneShift a.1 lo, laneShift a.2 hi)
    else if code == 0x2ea06c00 then both fun x y => if x.ult y then x else y
    else if code == 0x2ea01c00 then blend id
    else if code == 0x2ee01c00 then blend (~~~·)
    else .fault

/-- Address generation for ADR and ADRP, with a signed 21-bit immediate. -/
def address (pc word : Nat) : X :=
  let imm := (BitVec.ofNat 21 (bits word 5 19 * 4 + bits word 29 2)).signExtend 64
  if word.testBit 31 then BitVec.ofNat 64 (pc / 4096 * 4096) + (imm <<< 12)
  else BitVec.ofNat 64 pc + imm

def loadPair (s : State) (d addr base : Nat) (pool : List W) : Step :=
  if addr < base || (addr - base) % 4 != 0 then .fault else
  let i := (addr - base) / 4
  match pool[i]?, pool[i+1]? with
  | some a, some b => .next (s.setV d (a,b))
  | _, _ => .fault

/-- Indexed LDR is supported for a four-word window. Reject indices outside
    the window even if other bytes exist elsewhere in the image. -/
def loadTable (s : State) (d addr base : Nat) (pool : List W) (idx : W) : Step :=
  if addr < base || (addr - base) % 4 != 0 then .fault else
  match pool.drop ((addr - base) / 4) with
  | a :: b :: c :: e :: _ =>
    let v := if idx == 0 then a else if idx == 1 then b else if idx == 2 then c else e
    .checked (idx.ult 4) (s.setW d v)
  | _ => .fault

/-- Decode one raw instruction. The model accepts only forward conditional
    transfers and the immediate and register variants used by this suite. -/
def step (pc word base : Nat) (pool : List W) (s : State) : Step :=
  let d := bits word 0 5
  let n := bits word 5 5
  let m := bits word 16 5
  let op := bits word 29 2
  let sub := word.testBit 30
  let flags := word.testBit 29
  let sh := bits word 22 2
  let k := bits word 10 6
  let cc := bits word 12 4
  let a := s.w n
  let b := s.w m
  let dst := fun v => Step.next (s.setW d v)
  if word >= 2^32 then .fault
  else if word == 0xd65f03c0 then .ret
  else if word == 0xd503201f then .next s
  else if word &&& 0x9fc00000 == 0x12000000 && k < 31 && (d != 31 || op == 3) then
    -- Logical immediates with 32-bit element size.
    logic s d n op ((BitVec.ofNat 32 (2^(k+1) - 1)).rotateRight m)
  else if word &&& 0x9f800000 == 0x11000000 && n != 31 && (d != 31 || flags) then
    let imm := bits word 10 12 <<< (12 * bits word 22 1)
    arith s d a (BitVec.ofNat 32 imm) sub flags false
  else if word &&& 0x9f208000 == 0x0b000000 && sh != 3 then
    arith s d a (shifted b sh k) sub flags (n == 31)
  else if word &&& 0x9fe00000 == 0x0b200000 && n != 31 && (d != 31 || flags) &&
      bits word 10 3 <= 4 && bits word 14 1 == 0 then
    let ext := field b 0 (if word.testBit 13 then 16 else 8) (word.testBit 15)
    arith s d a (ext <<< bits word 10 3) sub flags false
  else if word &&& 0x9f008000 == 0x0a000000 then
    let shiftedB := shifted b sh k
    logic s d n op (if word.testBit 21 then ~~~shiftedB else shiftedB)
  else if word &&& 0x9fe08000 == 0x13000000 && op != 3 then bitfield s d n op m k
  else if word &&& 0x9fc00000 == 0x12800000 && op != 1 then
    let start := bits word 21 1 * 16
    let v := BitVec.ofNat 32 (bits word 5 16 <<< start)
    dst (if op == 0 then ~~~v else if op == 2 then v else insertBits (s.w d) v start 16)
  else if word &&& 0xbfe00800 == 0x1a800000 then select s d n m cc sub (word.testBit 10)
  else if word &&& 0xffe00410 == 0x7a400000 then
    let cmp := compareFlags a (if word.testBit 11 then BitVec.ofNat 32 m else b)
    .next { s with flags := fun i => if s.flags cc then cmp i else literal d i }
  else if word &&& 0xffe08000 == 0x1b000000 then
    let r := bits word 10 5
    dst (if r == 31 then a * b else a * b + s.w r)
  else if word &&& 0xffe0fc00 == 0x1ac02000 then dst (a <<< (b &&& 31#32))
  else if word &&& 0xffe0fc00 == 0x1ac02400 then dst (a >>> (b &&& 31#32))
  else if word &&& 0xffe0fc00 == 0x1ac00800 then dst (a.udiv b)
  else if word &&& 0xfffffc00 == 0x5ac00800 then dst (rev a)
  else if word &&& 0xffe0fc00 == 0x9ba07c00 then
    .next (s.setX d (a.zeroExtend 64 * b.zeroExtend 64))
  else if word &&& 0xffc0fc00 == 0xd340fc00 then
    .next (s.setX d (s.x n >>> bits word 16 6))
  else if word &&& 0xfffffc00 == 0x1e260000 then dst (s.vec n).1
  else if word &&& 0x1f000000 == 0x10000000 then .next (s.setAddr d (address pc word))
  else if word &&& 0xffc00000 == 0xfd400000 && n != 31 then
    match s.addr n with
    | some addr => loadPair s d (addr.toNat + bits word 10 12 * 8) base pool
    | none => .fault
  else if word &&& 0xffe0fc00 == 0xb8605800 && n != 31 then
    match s.addr n with
    | some addr => loadTable s d addr.toNat base pool b
    | none => .fault
  else if word &&& 0xff800000 == 0x34000000 then .branch (s.w d == 0) (bits word 5 19)
  else if word &&& 0xff800010 == 0x54000000 then .branch (s.flags d) (bits word 5 19)
  else vector s word d n m

def execute (base : Nat) (pool : List W) : Nat → Nat → List Nat → State → Option W
  | 0, _, _, _ => none
  | _, _, [], _ => none
  | fuel+1, pc, word :: tail, s =>
    match step pc word base pool s with
    | .ret => some (s.w 0)
    | .fault => none
    | .next t => execute base pool fuel (pc + 4) tail t
    | .checked ok t => if ok then execute base pool fuel (pc + 4) tail t else none
    | .branch taken off =>
      if taken then
        if off == 0 then none
        else execute base pool fuel (pc + 4 * off) (tail.drop (off-1)) s
      else execute base pool fuel (pc + 4) tail s

def run (pc : Nat) (code : List Nat) (base : Nat) (pool : List W) (x y z : W) : Option W :=
  execute base pool code.length pc code (initial x y z)

theorem maskedIndex (x : W) : (x &&& 3#32).ult 4 = true := by
  unfold BitVec.ult
  simp only [BitVec.toNat_and, decide_eq_true_eq]
  exact Nat.lt_succ_of_le (Nat.and_le_right (n := x.toNat) (m := 3))

/-- Candidate for the next state in generated straight-line proofs. The
    proof of `continueAt` requires a successful step even when using this
    helper, so the fallback can never justify a transition. -/
def proposed (base : Nat) (pool : List W) (pc word : Nat) (s : State) : State :=
  match step pc word base pool s with
  | .next t => t
  | _ => s

theorem continueAt {base pc word fuel : Nat} {pool : List W} {tail : List Nat}
    {s : State} {val : W} (t : State) (h : step pc word base pool s = .next t)
    (rest : execute base pool fuel (pc+4) tail t = some val) :
    execute base pool (fuel+1) pc (word :: tail) s = some val := by
  rw [execute, h]
  exact rest

end A64
