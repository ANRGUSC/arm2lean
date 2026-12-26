/-!
State and memory of the A64 machine model (Armv8.0-A base integer instructions, one core, EL0 view).

* Code and constants live in the configuration (`Config.rom`), not in the state. No store can change
  them, so instruction fetch never depends on the state.
* Writable memory lives in `State.mem`. Every access goes through the region map. An access that no
  region covers, or that a region does not permit, is a `Fault`, never a default value.

Usual normal form in proofs: a flat `State` structure whose `r` is a chain of `upd`.
-/
namespace Arm64.Machine

abbrev Word := BitVec 64
abbrev Half := BitVec 32
abbrev Byte := BitVec 8
/-- 0 to 30 are X0 to X30, 31 is SP, 32 is the zero register XZR. The decoder picks 31 or 32 for the
register number 31, as the instruction asks. -/
abbrev Reg := Fin 33
abbrev Mem := Word → Byte

/-! ### Accesses and regions -/

inductive Size | b | h | w | x
  deriving Repr, DecidableEq, Inhabited

@[simp] def Size.bytes : Size → Nat
  | .b => 1 | .h => 2 | .w => 4 | .x => 8

inductive Kind
  /-- Read and execute, contents in `Config.rom`. -/
  | rom
  /-- Read and write, contents in `State.mem`. -/
  | ram
  deriving Repr, DecidableEq, Inhabited

structure Region where
  base : Word
  size : Nat
  kind : Kind
  deriving Repr, DecidableEq, Inhabited

/-- All of `[a, a+n)` lies in the region. In `Nat`, so nothing wraps. -/
def Region.covers (g : Region) (a : Word) (n : Nat) : Bool :=
  decide (g.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ g.base.toNat + g.size)

structure Config where
  regions : List Region
  /-- Contents of all `rom` regions. -/
  rom : Mem

/-- The kind of the first region that covers `[a, a+n)`. -/
def kindIn : List Region → Word → Nat → Option Kind
  | [], _, _ => none
  | g :: gs, a, n => if g.covers a n then some g.kind else kindIn gs a n

def Config.kindAt (cfg : Config) (a : Word) (n : Nat) : Option Kind := kindIn cfg.regions a n

/-! ### Memory as a function -/

/-- Little-endian read, zero-extended. -/
def Mem.read (m : Mem) (sz : Size) (a : Word) : Word :=
  match sz with
  | .b => (m a).setWidth 64
  | .h => (m (a + 1) ++ m a).setWidth 64
  | .w => (m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a).setWidth 64
  | .x => m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++ m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- Little-endian write of the low `sz.bytes` bytes of `v`. -/
def Mem.write (m : Mem) (sz : Size) (a v : Word) : Mem :=
  fun x => let d := (x - a).toNat
    if d < sz.bytes then v.extractLsb' (8 * d) 8 else m x

/-- The low `sz.bytes` bytes, zero-extended. -/
def Size.trunc (sz : Size) (v : Word) : Word :=
  match sz with
  | .b => (v.setWidth 8).setWidth 64
  | .h => (v.setWidth 16).setWidth 64
  | .w => (v.setWidth 32).setWidth 64
  | .x => v

/-! ### State -/

structure Flags where
  n : Bool := false
  z : Bool := false
  c : Bool := false
  v : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure State where
  /-- X0 to X30 and SP. Index 32 is not used. -/
  r : Reg → Word
  /-- Address of the next instruction. -/
  pc : Word
  f : Flags := {}
  mem : Mem
  /-- Local exclusive monitor: address and number of bytes of the open load-exclusive. -/
  excl : Option (Word × Nat) := none

/-- Register file update. -/
def upd (f : Reg → Word) (i : Reg) (v : Word) : Reg → Word := fun j => if j = i then v else f j

/-- Register as an operand: the zero register reads as 0. -/
def State.get (s : State) (i : Reg) : Word := if i = 32 then 0 else s.r i

/-- Register write. A write to the zero register is dropped. -/
def State.set (s : State) (i : Reg) (v : Word) : State := if i = 32 then s else { s with r := upd s.r i v }

/-! ### Outcomes -/

inductive Fault where
  /-- No region covers the access or the region does not permit it. -/
  | access (addr : Word) (size : Nat) (write : Bool)
  /-- No code at this address, or the address is not a multiple of 4. -/
  | fetch (addr : Word)
  /-- Address of an exclusive, acquire or release access that is not a multiple of its size. -/
  | unaligned (addr : Word)
  /-- Memory access with SP as base while SP is not a multiple of 16. -/
  | spAlign
  /-- BRK. -/
  | brk (imm : Nat)
  /-- CONSTRAINED UNPREDICTABLE because of the state: a store-exclusive to another address or size
  than the open load-exclusive. -/
  | unpredictable
  deriving Repr, DecidableEq, Inhabited

inductive Result where
  | next (s : State)
  | fault (k : Fault)
  /-- The model has no meaning for this word. -/
  | unsupported (w : BitVec 32)
  /-- SVC. `s` is the state after it, with PC at the following instruction. The caller serves the call. -/
  | svc (imm : Nat) (s : State)
  deriving Inhabited

/-! ### Checked accesses -/

/-- Any alignment, as for normal memory with SCTLR_EL1.A = 0. -/
def State.load (cfg : Config) (s : State) (sz : Size) (a : Word) : Except Fault Word :=
  match cfg.kindAt a sz.bytes with
  | some .rom => .ok (cfg.rom.read sz a)
  | some .ram => .ok (s.mem.read sz a)
  | none => .error (.access a sz.bytes false)

def State.store (cfg : Config) (s : State) (sz : Size) (a v : Word) : Except Fault State :=
  match cfg.kindAt a sz.bytes with
  | some .ram => .ok { s with mem := s.mem.write sz a v }
  | _ => .error (.access a sz.bytes true)

/-- Instruction fetch: only from `rom`. -/
def fetch (cfg : Config) (a : Word) : Option (BitVec 32) :=
  if a.toNat % 4 ≠ 0 then none else
  match cfg.kindAt a 4 with
  | some .rom => some (cfg.rom (a + 3) ++ cfg.rom (a + 2) ++ cfg.rom (a + 1) ++ cfg.rom a)
  | _ => none

/-! ### Read-over-write lemmas -/

@[simp] theorem upd_apply (f : Reg → Word) (i j : Reg) (v : Word) :
    upd f i v j = if j = i then v else f j := rfl

theorem upd_same (f : Reg → Word) (i : Reg) (v : Word) : upd f i v i = v := by simp

theorem upd_ne (f : Reg → Word) {i j : Reg} (v : Word) (h : j ≠ i) : upd f i v j = f j := by simp [h]

theorem upd_upd (f : Reg → Word) (i : Reg) (v w : Word) : upd (upd f i v) i w = upd f i w := by
  funext j; simp only [upd]; split <;> rfl

theorem upd_comm (f : Reg → Word) {i j : Reg} (h : i ≠ j) (v w : Word) :
    upd (upd f i v) j w = upd (upd f j w) i v := by
  funext k; simp only [upd]
  by_cases h1 : k = i <;> by_cases h2 : k = j <;> simp_all

theorem get_of_ne (s : State) {i : Reg} (h : i ≠ 32) : s.get i = s.r i := by simp [State.get, h]
@[simp] theorem get_zr (s : State) : s.get 32 = 0 := rfl
theorem set_of_ne (s : State) {i : Reg} (h : i ≠ 32) (v : Word) : s.set i v = { s with r := upd s.r i v } := by
  simp [State.set, h]
@[simp] theorem set_zr (s : State) (v : Word) : s.set 32 v = s := rfl

/-- `[a, a+n)` and `[b, b+k)` share no address, wrap-around included. -/
def Disj (a : Word) (n : Nat) (b : Word) (k : Nat) : Prop :=
  n ≤ (b - a).toNat ∧ k ≤ (a - b).toNat

instance (a n b k) : Decidable (Disj a n b k) := inferInstanceAs (Decidable (_ ∧ _))

theorem Disj.symm {a n b k} (h : Disj a n b k) : Disj b k a n := ⟨h.2, h.1⟩

/-- Frame: a byte outside the stored range is unchanged. -/
theorem write_frame (m : Mem) (sz : Size) (a v x : Word) (h : sz.bytes ≤ (x - a).toNat) :
    Mem.write m sz a v x = m x := by
  simp only [Mem.write]; rw [ite_eq_right (by omega)]

theorem write_byte (m : Mem) (sz : Size) (a v x : Word) (h : (x - a).toNat < sz.bytes) :
    Mem.write m sz a v x = v.extractLsb' (8 * (x - a).toNat) 8 := by
  simp only [Mem.write]; rw [ite_eq_left h]

/-- A read sees only its own bytes. -/
theorem read_congr {m m' : Mem} {sz : Size} {a : Word}
    (h : ∀ i < sz.bytes, m (a + BitVec.ofNat 64 i) = m' (a + BitVec.ofNat 64 i)) :
    m.read sz a = m'.read sz a := by
  have h0 := h 0 (by cases sz <;> decide)
  simp only [BitVec.add_zero] at h0
  cases sz
  · simp only [Mem.read, h0]
  · have h1 : m (a + 1) = m' (a + 1) := h 1 (by decide)
    simp only [Mem.read, h0, h1]
  · have h1 : m (a + 1) = m' (a + 1) := h 1 (by decide)
    have h2 : m (a + 2) = m' (a + 2) := h 2 (by decide)
    have h3 : m (a + 3) = m' (a + 3) := h 3 (by decide)
    simp only [Mem.read, h0, h1, h2, h3]
  · have h1 : m (a + 1) = m' (a + 1) := h 1 (by decide)
    have h2 : m (a + 2) = m' (a + 2) := h 2 (by decide)
    have h3 : m (a + 3) = m' (a + 3) := h 3 (by decide)
    have h4 : m (a + 4) = m' (a + 4) := h 4 (by decide)
    have h5 : m (a + 5) = m' (a + 5) := h 5 (by decide)
    have h6 : m (a + 6) = m' (a + 6) := h 6 (by decide)
    have h7 : m (a + 7) = m' (a + 7) := h 7 (by decide)
    simp only [Mem.read, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Read over a disjoint write, any sizes. -/
theorem read_write_disj (m : Mem) {sz sz' : Size} {a b : Word} (v : Word)
    (h : Disj a sz.bytes b sz'.bytes) : (Mem.write m sz a v).read sz' b = m.read sz' b := by
  apply read_congr
  intro i hi
  apply write_frame
  obtain ⟨h1, h2⟩ := h
  have e : (b + BitVec.ofNat 64 i - a) = (b - a) + BitVec.ofNat 64 i := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_comm (-a)]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h4 : sz'.bytes ≤ 8 := by cases sz' <;> decide
  have h5 : sz.bytes ≤ 8 := by cases sz <;> decide
  rw [BitVec.toNat_sub] at h1 h2 ⊢
  have := a.isLt; have := b.isLt; omega

/-- Bit `i` of a read is a bit of the byte that holds it. -/
theorem read_bit (m : Mem) (sz : Size) (a : Word) (i : Nat) :
    (m.read sz a).getLsbD i = (decide (i < 8 * sz.bytes) && (m (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8)) := by
  have key : ∀ k, i / 8 = k → i < 8 * (k + 1) ∧ 8 * k ≤ i ∧ i % 8 = i - 8 * k := by intro k h; omega
  have e0 : BitVec.ofNat 64 0 = 0#64 := rfl
  by_cases hi : i < 8 * sz.bytes
  · have hk : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by
      cases sz <;> simp only [Size.bytes] at hi <;> omega
    simp only [hi, decide_true, Bool.true_and]
    rcases hk with h | h | h | h | h | h | h | h <;> obtain ⟨h1, h2, h3⟩ := key _ h <;> rw [h, h3] <;>
      cases sz <;> simp only [Size.bytes] at hi <;>
      first
      | (exfalso; omega)
      | (have hlt : i < 64 := by omega
         simp only [Mem.read, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hlt, decide_true, Bool.true_and]
         try rw [e0, BitVec.add_zero]
         repeat first
           | rw [ite_eq_left (by omega)]
           | rw [ite_eq_right (by omega)]
         first | rfl | (congr 1; omega))
  · simp only [hi, decide_false, Bool.false_and]
    cases sz <;> simp only [Size.bytes] at hi
    all_goals
      simp only [Mem.read, BitVec.getLsbD_setWidth, Bool.and_eq_false_iff]
      first
      | (right; exact BitVec.getLsbD_of_ge _ _ (by omega))
      | exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem trunc_bit (sz : Size) (v : Word) (i : Nat) :
    (sz.trunc v).getLsbD i = (decide (i < 8 * sz.bytes) && v.getLsbD i) := by
  by_cases h : i < 64
  · cases sz <;> simp only [Size.trunc, Size.bytes, BitVec.getLsbD_setWidth, h, decide_true, Bool.true_and, Nat.reduceMul]
      <;> first | done | (congr 1) | (simp [h])
  · have := BitVec.getLsbD_of_ge v i (by omega)
    cases sz <;> simp [Size.trunc, this]

/-- Read back what was written. -/
@[simp] theorem read_write_same (m : Mem) (sz : Size) (a v : Word) :
    (Mem.write m sz a v).read sz a = sz.trunc v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [read_bit, trunc_bit]
  by_cases h : i < 8 * sz.bytes
  · have hb : sz.bytes ≤ 8 := by cases sz <;> decide
    have e : (a + BitVec.ofNat 64 (i / 8) - a).toNat = i / 8 := by
      have : a + BitVec.ofNat 64 (i / 8) - a = BitVec.ofNat 64 (i / 8) := by
        rw [BitVec.add_comm, BitVec.add_sub_cancel]
      rw [this, BitVec.toNat_ofNat]; omega
    rw [write_byte _ _ _ _ _ (by rw [e]; omega), e, BitVec.getLsbD_extractLsb']
    have h8 : i % 8 < 8 := by omega
    simp only [h, h8, decide_true, Bool.true_and]; congr 1; omega
  · simp only [h, decide_false, Bool.false_and]

/-- Same base, two constant offsets. -/
theorem read_write_off (m : Mem) {sz sz' : Size} (p i j v : Word)
    (h : Disj i sz.bytes j sz'.bytes) :
    (Mem.write m sz (p + i) v).read sz' (p + j) = m.read sz' (p + j) := by
  apply read_write_disj
  have e : ∀ i j : Word, (p + j) - (p + i) = j - i := by
    intro i j; simp only [← BitVec.toNat_inj, BitVec.toNat_sub, BitVec.toNat_add]
    have := p.isLt; have := i.isLt; have := j.isLt; omega
  unfold Disj; rw [e, e]; exact h

theorem store_ram {cfg : Config} {s : State} {sz : Size} {a v : Word}
    (hk : cfg.kindAt a sz.bytes = some .ram) :
    s.store cfg sz a v = .ok { s with mem := s.mem.write sz a v } := by simp only [State.store, hk]

theorem load_ram {cfg : Config} {s : State} {sz : Size} {a : Word}
    (hk : cfg.kindAt a sz.bytes = some .ram) : s.load cfg sz a = .ok (s.mem.read sz a) := by
  simp only [State.load, hk]

theorem load_rom {cfg : Config} {s : State} {sz : Size} {a : Word}
    (hk : cfg.kindAt a sz.bytes = some .rom) : s.load cfg sz a = .ok (cfg.rom.read sz a) := by
  simp only [State.load, hk]

/-- No successful store changes a byte outside its range. -/
theorem store_frame {cfg : Config} {s s' : State} {sz : Size} {a v : Word}
    (h : s.store cfg sz a v = .ok s') {x : Word} (hx : sz.bytes ≤ (x - a).toNat) :
    s'.mem x = s.mem x := by
  unfold State.store at h
  split at h
  · cases h; exact write_frame _ _ _ _ _ hx
  · cases h

end Arm64.Machine
