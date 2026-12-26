import Arm64.Prove.Basic
/-!
One rule per instruction form. A rule takes the state before the instruction and leaves the goal for
the state after it. Values are functions of registers, never of the whole machine state.
-/
namespace Arm64.Prove
open Arm64.Machine

variable {E : Env} {img : Image} {G : List Seg} {r : Reg → Word} {pc : Word} {f : Flags}
  {C : List Mm} {Q : (Reg → Word) → List Mm → Prop}

/-- Register operand: index 32 reads as 0. -/
def gt (r : Reg → Word) (i : Reg) : Word := if i = 32 then 0 else r i
/-- Register write: one to index 32 is dropped. -/
def st (r : Reg → Word) (i : Reg) (v : Word) : Reg → Word := if i = 32 then r else upd r i v

def oval (o : Opnd) (sf : Bool) (r : Reg → Word) : Word :=
  match o with
  | .imm v => v
  | .sh rm t k => if sf then t.val (gt r rm) k else up (t.val (lo (gt r rm)) k)
  | .ext rm e k => e.val (gt r rm) <<< k

/-- `exec` leads to a state from which the run meets `Q`. -/
def EX (E : Env) (G : List Seg) (i : Instr) (r : Reg → Word) (pc : Word) (f : Flags)
    (C : List Mm) (Q : (Reg → Word) → List Mm → Prop) : Prop :=
  ∀ m, Rep E G C m → ∃ r' pc' f' C' m', exec E.cfg i (St E.σ r pc f m) = .next (St E.σ r' pc' f' m') ∧
    Rep E G C' m' ∧ WP E G r' pc' f' C' Q

theorem WP.ex (hE : E.Ok img G) {i} (hi : instr img pc = some i) (h : EX E G i r pc f C Q) : WP E G r pc f C Q :=
  WP.step hE hi h

/-! ### No memory access -/

private theorem mk {i r' pc' f'} (hx : ∀ m, exec E.cfg i (St E.σ r pc f m) = .next (St E.σ r' pc' f' m))
    (h : WP E G r' pc' f' C Q) : EX E G i r pc f C Q :=
  fun m hm => ⟨r', pc', f', C, m, hx m, hm, h⟩

theorem st_get (i : Reg) {m} : (St E.σ r pc f m).get i = gt r i := rfl
theorem st_set (i : Reg) {v m} : (St E.σ r pc f m).set i v = St E.σ (st r i v) pc f m := by
  unfold State.set st; split <;> rfl
theorem st_put (i : Reg) {v m} : (St E.σ r pc f m).put i v = .next (St E.σ (st r i v) (pc + 4) f m) := by
  simp only [State.put, st_set]; rfl
theorem opnd_val (o : Opnd) {sf m} : o.val sf (St E.σ r pc f m) = oval o sf r := by cases o <;> rfl

theorem EX.nop (h : WP E G r (pc + 4) f C Q) : EX E G .nop r pc f C Q := mk (fun _ => rfl) h

theorem EX.adr {page rd d} (h : WP E G (st r rd ((if page then pc &&& ~~~0xfff#64 else pc) + d)) (pc + 4) f C Q) :
    EX E G (.adr page rd d) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h

/-- Value of a data processing instruction in the register. -/
def aluv (op : Alu) (sf : Bool) (a b : Word) (c : Bool) : Word := if sf then op.val a b c else up (op.val (lo a) (lo b) c)
def aluf (op : Alu) (sf : Bool) (a b : Word) (c : Bool) : Flags := if sf then op.flags a b c else op.flags (lo a) (lo b) c

theorem EX.alu {op sf rd rn o} (h : WP E G (st r rd (aluv op sf (gt r rn) (oval o sf r) f.c)) (pc + 4) f C Q) :
    EX E G (.alu op false sf rd rn o) r pc f C Q :=
  mk (fun m => by cases sf <;> simp only [exec, opnd_val, st_get, st_set, State.adv, Bool.false_eq_true, ↓reduceIte] <;> rfl) h
theorem EX.aluS {op sf rd rn o} (h : WP E G (st r rd (aluv op sf (gt r rn) (oval o sf r) f.c)) (pc + 4)
    (aluf op sf (gt r rn) (oval o sf r) f.c) C Q) :
    EX E G (.alu op true sf rd rn o) r pc f C Q :=
  mk (fun m => by cases sf <;> simp only [exec, opnd_val, st_get, st_set, State.adv, Bool.false_eq_true, ↓reduceIte] <;> rfl) h

theorem EX.movi {rd v} (h : WP E G (st r rd v) (pc + 4) f C Q) : EX E G (.movi rd v) r pc f C Q :=
  mk (fun m => by simp only [exec, st_put]) h
theorem EX.movk {sf rd} {v : BitVec 16} {k : Nat}
    (h : WP E G (st r rd (((if sf then gt r rd else up (lo (gt r rd))) &&& ~~~(0xffff#64 <<< k)) ||| (v.setWidth 64 <<< k))) (pc + 4) f C Q) :
    EX E G (.movk sf rd v k) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h

/-- `Fill.val` in the forms that a compiler means: shift, truncation, extension of a field. -/
def bfv {n : Nat} (k : Fill) (d x : BitVec n) (src dst w : Nat) : BitVec n :=
  match k with
  | .zero =>
    if src = 0 then (if dst + w = n then x <<< dst else (x.setWidth w).setWidth n <<< dst)
    else (if src + w = n then x >>> src else (x.extractLsb' src w).setWidth n) <<< dst
  | .sign =>
    (if src + w = n then x.sshiftRight src
     else if src = 0 then (x.setWidth w).signExtend n else (x.extractLsb' src w).signExtend n) <<< dst
  | .keep => (d &&& ~~~(ones n w <<< dst)) ||| ((if src = 0 then (x.setWidth w).setWidth n else (x.extractLsb' src w).setWidth n) <<< dst)

theorem ones_bit {n k i : Nat} (hk : k ≤ n) : (ones n k).getLsbD i = decide (i < k) := by
  have : (2 : Nat) ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hk
  have := Nat.two_pow_pos k
  simp only [ones, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < k
  · simp [h, show i < n by omega]
  · simp [h]

theorem field_eq {n : Nat} (x : BitVec n) {src w : Nat} (hw : w ≤ n) :
    (x >>> src) &&& ones n w = (if src = 0 then (x.setWidth w).setWidth n else (x.extractLsb' src w).setWidth n) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases h : src = 0
  · subst h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ones_bit hw, ↓reduceIte, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    exact Bool.and_comm _ _
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, ones_bit hw, h, ↓reduceIte, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb']
    exact Bool.and_comm _ _

theorem sext_eq {n : Nat} (x : BitVec n) {src w : Nat} (hw : 1 ≤ w) (hs : src + w ≤ n) :
    (x <<< (n - src - w)).sshiftRight (n - w) = (x.extractLsb' src w).signExtend n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm : (x <<< (n - src - w)).msb = x.getLsbD (src + w - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft]
    simp only [show n - 1 < n by omega, decide_true, Bool.true_and, show ¬ n - 1 < n - src - w by omega, decide_false, Bool.not_false]
    congr 1; omega
  have hm' : (x.extractLsb' src w).msb = x.getLsbD (src + w - 1) := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb']
    simp only [show w - 1 < w by omega, decide_true, Bool.true_and]; congr 1; omega
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, show ¬ n ≤ i by omega, decide_false,
    Bool.not_false, hm, hm']
  by_cases h : i < w
  · rw [ite_eq_left (by omega), ite_eq_left h, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_extractLsb']
    simp only [show n - w + i < n by omega, show ¬ n - w + i < n - src - w by omega, h, decide_true, decide_false, Bool.true_and, Bool.not_false]
    congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right h]

theorem bfv_eq {n : Nat} (k : Fill) (d x : BitVec n) {src dst w : Nat} (hw : 1 ≤ w) (hs : src + w ≤ n) (_ : dst + w ≤ n) :
    k.val d x src dst w = bfv k d x src dst w := by
  have hwn : w ≤ n := by omega
  cases k
  · simp only [Fill.val, bfv]
    by_cases h0 : src = 0
    · subst h0; simp only [↓reduceIte]
      split
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, ones_bit hwn, BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and, Nat.zero_add]
        by_cases h1 : i < dst
        · simp [h1]
        · simp [h1, show i - dst < w by omega]
      · rw [field_eq x hwn]; simp
    · simp only [h0, ↓reduceIte]
      split
      · congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_and, ones_bit hwn, BitVec.getLsbD_ushiftRight]
        by_cases h2 : i < w
        · simp [h2]
        · simp [h2, BitVec.getLsbD_of_ge x (src + i) (by omega)]
      · rw [field_eq x hwn]; simp [h0]
  · simp only [Fill.val, bfv]; congr 1
    split
    · rename_i h
      rw [show n - src - w = 0 by omega, show n - w = src by omega]; simp
    · rw [sext_eq x hw hs]; split
      · rename_i h; subst h; congr 1
        apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
      · rfl
  · simp only [Fill.val, bfv, field_eq x hwn]

theorem EX.bf {k sf rd rn src dst w} (hf : decide (1 ≤ w ∧ src + w ≤ (if sf then 64 else 32) ∧ dst + w ≤ (if sf then 64 else 32)) = true)
    (h : WP E G (st r rd (if sf then bfv k (gt r rd) (gt r rn) src dst w else up (bfv k (lo (gt r rd)) (lo (gt r rn)) src dst w))) (pc + 4) f C Q) :
    EX E G (.bf k sf rd rn src dst w) r pc f C Q := by
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hf
  refine mk (fun m => ?_) h
  cases sf
  · simp only [exec, st_put, st_get, Bool.false_eq_true, ↓reduceIte] at *; rw [bfv_eq k _ _ h1 h2 h3]
  · simp only [exec, st_put, st_get, ↓reduceIte] at *; rw [bfv_eq k _ _ h1 h2 h3]

theorem EX.extr {sf rd rn rm k}
    (h : WP E G (st r rd (if sf then (gt r rm >>> k) ||| (gt r rn <<< (64 - k)) else up ((lo (gt r rm) >>> k) ||| (lo (gt r rn) <<< (32 - k))))) (pc + 4) f C Q) :
    EX E G (.extr sf rd rn rm k) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h
/-- ROR by a constant. -/
theorem EX.ror {sf rd rn k} (hk : decide (k < if sf then 64 else 32) = true)
    (h : WP E G (st r rd (if sf then (gt r rn).rotateRight k else up ((lo (gt r rn)).rotateRight k))) (pc + 4) f C Q) :
    EX E G (.extr sf rd rn rn k) r pc f C Q := by
  have hk := of_decide_eq_true hk
  refine EX.extr ?_
  cases sf <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;>
    (rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hk] at h; exact h)

theorem EX.shv {t sf rd rn rm}
    (h : WP E G (st r rd (if sf then t.val (gt r rn) ((gt r rm).toNat % 64) else up (t.val (lo (gt r rn)) ((gt r rm).toNat % 32)))) (pc + 4) f C Q) :
    EX E G (.shv t sf rd rn rm) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h

/-- `divVal` with the operations as such. -/
def divv {n : Nat} (sg : Bool) (a b : BitVec n) : BitVec n := if sg then a.sdiv b else a / b
theorem EX.div {sg sf rd rn rm}
    (h : WP E G (st r rd (if sf then divv sg (gt r rn) (gt r rm) else up (divv sg (lo (gt r rn)) (lo (gt r rm))))) (pc + 4) f C Q) :
    EX E G (.div sg sf rd rn rm) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h

/-- Value of a one-operand instruction. -/
def unv (op : Un) (sf : Bool) (x : Word) : Word :=
  match op with
  | .rbit => if sf then x.reverse else up (lo x).reverse
  | .clz => if sf then x.clz else up (lo x).clz
  | .cls => if sf then clsVal x else up (clsVal (lo x))
  | .rev16 => if sf then rev16Val x else up (byte x 2 ++ byte x 3 ++ byte x 0 ++ byte x 1)
  | .rev32 => if sf then rev32Val x else up (byte x 0 ++ byte x 1 ++ byte x 2 ++ byte x 3)
  | .rev => revVal (if sf then x else up (lo x))
theorem byte_lo (x : Word) {i : Nat} (h : i < 4) : byte (up (lo x)) i = byte x i := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [byte, hj, show 8 * i + j < 32 by omega, show 8 * i + j < 64 by omega]
theorem byte_hi (x : Word) {i : Nat} (h : 4 ≤ i) : byte (up (lo x)) i = 0#8 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [byte, hj, show ¬ 8 * i + j < 32 by omega]
theorem zero_bytes (a b c d : Byte) : (0#8 ++ 0#8 ++ 0#8 ++ 0#8 ++ a ++ b ++ c ++ d : BitVec 64) = up (a ++ b ++ c ++ d) := by
  have key : ∀ {k m : Nat} (x : BitVec k) (y : BitVec m), (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
    intro k m x y; rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (a ++ b ++ c ++ d).isLt (by decide))]
  simp only [key]; simp
theorem rev16_lo (x : Word) : rev16Val (up (lo x)) = up (byte x 2 ++ byte x 3 ++ byte x 0 ++ byte x 1) := by
  rw [← zero_bytes, rev16Val]
  rw [byte_lo _ (show 0 < 4 by omega), byte_lo _ (show 1 < 4 by omega), byte_lo _ (show 2 < 4 by omega), byte_lo _ (show 3 < 4 by omega),
    byte_hi _ (show 4 ≤ 4 by omega), byte_hi _ (show 4 ≤ 5 by omega), byte_hi _ (show 4 ≤ 6 by omega), byte_hi _ (show 4 ≤ 7 by omega)]
theorem rev32_lo (x : Word) : rev32Val (up (lo x)) = up (byte x 0 ++ byte x 1 ++ byte x 2 ++ byte x 3) := by
  rw [← zero_bytes, rev32Val]
  rw [byte_lo _ (show 0 < 4 by omega), byte_lo _ (show 1 < 4 by omega), byte_lo _ (show 2 < 4 by omega), byte_lo _ (show 3 < 4 by omega),
    byte_hi _ (show 4 ≤ 4 by omega), byte_hi _ (show 4 ≤ 5 by omega), byte_hi _ (show 4 ≤ 6 by omega), byte_hi _ (show 4 ≤ 7 by omega)]
theorem EX.un {op sf rd rn} (h : WP E G (st r rd (unv op sf (gt r rn))) (pc + 4) f C Q) :
    EX E G (.un op sf rd rn) r pc f C Q := by
  refine mk (fun m => ?_) h
  simp only [exec, st_put, st_get]
  cases op <;> cases sf <;> simp only [unv, Bool.false_eq_true, ↓reduceIte, rev16_lo, rev32_lo]

/-- Product and sum of MADD and MSUB. The product comes first, as in a sum in normal form. -/
theorem EX.madd {sub sf rd rn rm ra}
    (h : WP E G (st r rd (if sf then (if sub then gt r ra - gt r rn * gt r rm else gt r ra + gt r rn * gt r rm)
      else up (if sub then lo (gt r ra) - lo (gt r rn) * lo (gt r rm) else lo (gt r ra) + lo (gt r rn) * lo (gt r rm)))) (pc + 4) f C Q) :
    EX E G (.madd sub sf rd rn rm ra) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h

def wide (sg : Bool) (x : Word) : Word := if sg then (lo x).signExtend 64 else up (lo x)
theorem EX.maddl {sg sub rd rn rm ra}
    (h : WP E G (st r rd (if sub then gt r ra - wide sg (gt r rn) * wide sg (gt r rm) else gt r ra + wide sg (gt r rn) * wide sg (gt r rm))) (pc + 4) f C Q) :
    EX E G (.maddl sg sub rd rn rm ra) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h
def wide128 (sg : Bool) (x : Word) : BitVec 128 := if sg then x.signExtend 128 else x.setWidth 128
theorem EX.mulh {sg rd rn rm} (h : WP E G (st r rd ((wide128 sg (gt r rn) * wide128 sg (gt r rm)).extractLsb' 64 64)) (pc + 4) f C Q) :
    EX E G (.mulh sg rd rn rm) r pc f C Q := mk (fun m => by simp only [exec, st_put]; rfl) h

/-! ### Conditions as values -/

/-- CSEL and its relatives, with the condition as a proposition. -/
theorem EX.csel {k sf rd rn rm c} {P : Prop} [dP : Decidable P] (hc : (c.holds f = true) = P)
    (h : WP E G (st r rd (if sf then (if P then gt r rn else k.val (gt r rm)) else up (if P then lo (gt r rn) else k.val (lo (gt r rm))))) (pc + 4) f C Q) :
    EX E G (.csel k sf rd rn rm c) r pc f C Q := by
  subst hc
  cases Subsingleton.elim dP (instDecidableEqBool _ _)
  exact mk (fun m => by simp only [exec, st_put]; rfl) h
theorem EX.cselT {k sf rd rn rm c} (hc : c.holds f = true)
    (h : WP E G (st r rd (if sf then gt r rn else up (lo (gt r rn)))) (pc + 4) f C Q) :
    EX E G (.csel k sf rd rn rm c) r pc f C Q :=
  mk (fun m => by simp only [exec, st_put, show (St E.σ r pc f m).f = f from rfl, hc, ↓reduceIte]; rfl) h
theorem EX.cselF {k sf rd rn rm c} (hc : (c.holds f = true) = False)
    (h : WP E G (st r rd (if sf then k.val (gt r rm) else up (k.val (lo (gt r rm))))) (pc + 4) f C Q) :
    EX E G (.csel k sf rd rn rm c) r pc f C Q := by
  have hc : c.holds f = false := by cases h : c.holds f <;> simp_all
  exact mk (fun m => by simp only [exec, st_put, show (St E.σ r pc f m).f = f from rfl, hc, Bool.false_eq_true, ↓reduceIte]; rfl) h

def ccf (sub sf : Bool) (a b : Word) : Flags := aluf (if sub then .sub else .add) sf a b false
theorem EX.ccmp {sub sf rn o f' c} {P : Prop} [dP : Decidable P] (hc : (c.holds f = true) = P)
    (h : WP E G r (pc + 4) (if P then ccf sub sf (gt r rn) (oval o sf r) else f') C Q) : EX E G (.ccmp sub sf rn o f' c) r pc f C Q := by
  subst hc
  cases Subsingleton.elim dP (instDecidableEqBool _ _)
  exact mk (fun m => by cases sf <;> simp only [exec, opnd_val, st_get, State.adv, Bool.false_eq_true, ↓reduceIte] <;> rfl) h
theorem EX.ccmpT {sub sf rn o f' c} (hc : c.holds f = true)
    (h : WP E G r (pc + 4) (ccf sub sf (gt r rn) (oval o sf r)) C Q) : EX E G (.ccmp sub sf rn o f' c) r pc f C Q :=
  EX.ccmp (P := True) (by simp [hc]) (by simpa using h)
theorem EX.ccmpF {sub sf rn o f' c} (hc : (c.holds f = true) = False)
    (h : WP E G r (pc + 4) f' C Q) : EX E G (.ccmp sub sf rn o f' c) r pc f C Q :=
  EX.ccmp (P := False) hc (by simpa using h)

/-! ### Branches -/

theorem EX.b {d} (h : WP E G r (pc + d) f C Q) : EX E G (.b d) r pc f C Q := mk (fun _ => rfl) h
theorem EX.bl {d} (h : WP E G (upd r 30 (pc + 4)) (pc + d) f C Q) : EX E G (.bl d) r pc f C Q := mk (fun _ => rfl) h
theorem EX.br {rn t} (he : gt r rn = t) (h : WP E G r t f C Q) : EX E G (.br rn) r pc f C Q :=
  mk (fun _ => by subst he; rfl) h
theorem EX.ret {rn t} (he : gt r rn = t) (h : WP E G r t f C Q) : EX E G (.ret rn) r pc f C Q :=
  mk (fun _ => by subst he; rfl) h
theorem EX.blr {rn t} (he : gt r rn = t) (h : WP E G (upd r 30 (pc + 4)) t f C Q) : EX E G (.blr rn) r pc f C Q :=
  mk (fun _ => by subst he; rfl) h

/-- A conditional branch in general: `b` is the condition as the machine evaluates it. -/
private theorem two {i} {b : Bool} {d : Word}
    (hx : ∀ m, exec E.cfg i (St E.σ r pc f m) = if b then .next (St E.σ r (pc + d) f m) else .next (St E.σ r (pc + 4) f m))
    (h1 : b = true → WP E G r (pc + d) f C Q) (h2 : b = false → WP E G r (pc + 4) f C Q) : EX E G i r pc f C Q := by
  cases b
  · exact mk (fun m => (hx m).trans rfl) (h2 rfl)
  · exact mk (fun m => (hx m).trans rfl) (h1 rfl)
theorem EX.bcond {c d} (h1 : c.holds f = true → WP E G r (pc + d) f C Q)
    (h2 : c.holds f = false → WP E G r (pc + 4) f C Q) : EX E G (.bcond c d) r pc f C Q := two (fun _ => rfl) h1 h2
/-- The condition of CBZ and CBNZ. -/
def czb (nz sf : Bool) (x : Word) : Bool := (if sf then x == 0 else lo x == 0) != nz
theorem EX.cbz {nz sf rt d} (h1 : czb nz sf (gt r rt) = true → WP E G r (pc + d) f C Q)
    (h2 : czb nz sf (gt r rt) = false → WP E G r (pc + 4) f C Q) : EX E G (.cbz nz sf rt d) r pc f C Q := two (fun _ => rfl) h1 h2
theorem EX.tbz {nz rt k d} (h1 : ((gt r rt).getLsbD k == nz) = true → WP E G r (pc + d) f C Q)
    (h2 : ((gt r rt).getLsbD k == nz) = false → WP E G r (pc + 4) f C Q) : EX E G (.tbz nz rt k d) r pc f C Q := two (fun _ => rfl) h1 h2

/-! ### Memory -/

def ael (a : Addr) (r : Reg → Word) (pc : Word) : Word :=
  match a with
  | .lit d => pc + d
  | .off rn d | .pre rn d => r rn + d
  | .post rn _ => r rn
  | .reg rn rm e k => r rn + e.val (gt r rm) <<< k

/-- `r'` after the write-back of the base, which is computed from `r`. -/
def awb (a : Addr) (r r' : Reg → Word) : Reg → Word :=
  match a with
  | .pre rn d | .post rn d => upd r' rn (r rn + d)
  | _ => r'

theorem addr_ea (a : Addr) {m} : a.ea (St E.σ r pc f m) = ael a r pc := by cases a <;> rfl
theorem addr_wb (a : Addr) {m m' r'} : a.wb (St E.σ r pc f m) (St E.σ r' pc f m') = St E.σ (awb a r r') pc f m' := by
  cases a <;> rfl

/-- Whether SP is the base. -/
def isSp (a : Addr) : Bool := match a.base with | some rn => rn == 31 | none => false
theorem not_bad {a : Addr} (h : isSp a = true → (r 31).toNat % 16 = 0) {m} : a.bad (St E.σ r pc f m) = false := by
  unfold isSp at h; unfold Addr.bad
  cases h1 : a.base with
  | none => rfl
  | some rn =>
    simp only [h1, spBad] at h ⊢
    cases h2 : rn == 31
    · rfl
    · simp only [Bool.true_and, bne_eq_false_iff_eq]; exact h h2

theorem load_seg (hE : E.Ok img G) {m} (hm : Rep E G C m) {k off : Nat} {g : Seg} {c : Mm} {sz : Size}
    (hG : G[k]? = some g) (hC : C[k]? = some c) (hn : off + sz.bytes ≤ g.2) :
    (St E.σ r pc f m).load E.cfg sz (g.at off) = .ok (c.load sz off) := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hG
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hC
  rw [load_ram (hE.ram k hk off sz.bytes (by cases sz <;> decide) hn), Mm.load_eq, ← read_rep hm hk hn]; rfl

theorem load_code (hE : E.Ok img G) {m a} {sz : Size} (hk : codeHas img a sz.bytes = true) :
    (St E.σ r pc f m).load E.cfg sz a = .ok (img.rom.read sz a) := by
  rw [load_rom (hE.code a sz.bytes (by cases sz <;> decide) hk), hE.rom]

theorem store_seg (hE : E.Ok img G) {m} (hm : Rep E G C m) {k off : Nat} {g : Seg} {c : Mm} {sz : Size} (v : Word)
    (hG : G[k]? = some g) (hC : C[k]? = some c) (hn : off + sz.bytes ≤ g.2) :
    ∃ m', (St E.σ r pc f m).store E.cfg sz (g.at off) v = .ok (St E.σ r pc f m') ∧
      Rep E G (C.set k (.wr off sz v c)) m' := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hG
  obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.1 hC
  exact ⟨_, store_ram (hE.ram k hk off sz.bytes (by cases sz <;> decide) hn), write_rep hE hm hk hn v⟩

/-- Load with the value given. -/
theorem EX.ldrV (hE : E.Ok img G) {sz k' rt a} {k off : Nat} {g : Seg} {c : Mm} {v : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp a = true → (r 31).toNat % 16 = 0)
    (hea : ael a r pc = g.at off) (hn : off + sz.bytes ≤ g.2) (hv : c.load sz off = v)
    (h : WP E G (st (awb a r r) rt (Ld.val k' sz v)) (pc + 4) f C Q) :
    EX E G (.ldr sz k' rt a) r pc f C Q := by
  intro m hm
  refine ⟨_, _, _, _, m, ?_, hm, h⟩
  simp only [exec, not_bad hsp, addr_ea, hea, load_seg hE hm hG hC hn, addr_wb, hv, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

theorem EX.ldrCode (hE : E.Ok img G) {sz k' rt a} {x v : Word} (hsp : isSp a = true → (r 31).toNat % 16 = 0)
    (hea : ael a r pc = x) (hk : codeHas img x sz.bytes = true) (hv : img.rom.read sz x = v)
    (h : WP E G (st (awb a r r) rt (Ld.val k' sz v)) (pc + 4) f C Q) :
    EX E G (.ldr sz k' rt a) r pc f C Q := by
  intro m hm
  refine ⟨_, _, _, _, m, ?_, hm, h⟩
  simp only [exec, not_bad hsp, addr_ea, hea, load_code hE hk, addr_wb, hv, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

theorem EX.str (hE : E.Ok img G) {sz rt a} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp a = true → (r 31).toNat % 16 = 0)
    (hea : ael a r pc = g.at off) (hn : off + sz.bytes ≤ g.2)
    (h : WP E G (awb a r r) (pc + 4) f (C.set k (.wr off sz (gt r rt) c)) Q) :
    EX E G (.str sz rt a) r pc f C Q := by
  intro m hm
  obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) hE hm (gt r rt) hG hC hn
  refine ⟨_, _, _, _, m', ?_, h2, h⟩
  simp only [exec, not_bad hsp, addr_ea, hea, st_get, h1, addr_wb, Bool.false_eq_true, ↓reduceIte]; rfl

theorem seg_add {g : Seg} {off n : Nat} : g.at off + BitVec.ofNat 64 n = g.at (off + n) := by
  simp only [Seg.at, BitVec.ofNat_add, BitVec.add_assoc]

theorem EX.ldpV (hE : E.Ok img G) {sz k' rt rt2 a} {k off : Nat} {g : Seg} {c : Mm} {v u : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp a = true → (r 31).toNat % 16 = 0)
    (hea : ael a r pc = g.at off) (hn : off + 2 * sz.bytes ≤ g.2) (hv : c.load sz off = v) (hu : c.load sz (off + sz.bytes) = u)
    (h : WP E G (st (st (awb a r r) rt (Ld.val k' sz v)) rt2 (Ld.val k' sz u)) (pc + 4) f C Q) :
    EX E G (.ldp sz k' rt rt2 a) r pc f C Q := by
  intro m hm
  refine ⟨_, _, _, _, m, ?_, hm, h⟩
  simp only [exec, not_bad hsp, addr_ea, hea, seg_add, load_seg hE hm hG hC (show off + sz.bytes ≤ g.2 by omega),
    load_seg hE hm hG hC (show off + sz.bytes + sz.bytes ≤ g.2 by omega), addr_wb, hv, hu, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

theorem EX.ldpCode (hE : E.Ok img G) {sz k' rt rt2 a} {x v u : Word} (hsp : isSp a = true → (r 31).toNat % 16 = 0)
    (hea : ael a r pc = x) (hk : codeHas img x sz.bytes = true) (hk' : codeHas img (x + BitVec.ofNat 64 sz.bytes) sz.bytes = true)
    (hv : img.rom.read sz x = v) (hu : img.rom.read sz (x + BitVec.ofNat 64 sz.bytes) = u)
    (h : WP E G (st (st (awb a r r) rt (Ld.val k' sz v)) rt2 (Ld.val k' sz u)) (pc + 4) f C Q) :
    EX E G (.ldp sz k' rt rt2 a) r pc f C Q := by
  intro m hm
  refine ⟨_, _, _, _, m, ?_, hm, h⟩
  simp only [exec, not_bad hsp, addr_ea, hea, load_code hE hk, load_code hE hk', addr_wb, hv, hu, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

theorem EX.stp (hE : E.Ok img G) {sz rt rt2 a} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp a = true → (r 31).toNat % 16 = 0)
    (hea : ael a r pc = g.at off) (hn : off + 2 * sz.bytes ≤ g.2)
    (h : WP E G (awb a r r) (pc + 4) f (C.set k (.wr (off + sz.bytes) sz (gt r rt2) (.wr off sz (gt r rt) c))) Q) :
    EX E G (.stp sz rt rt2 a) r pc f C Q := by
  intro m hm
  obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) hE hm (gt r rt) hG hC (show off + sz.bytes ≤ g.2 by omega)
  have hC' : (C.set k (.wr off sz (gt r rt) c))[k]? = some (.wr off sz (gt r rt) c) := by
    obtain ⟨hk, _⟩ := List.getElem?_eq_some_iff.1 hC
    rw [List.getElem?_set_self hk]
  obtain ⟨m'', h3, h4⟩ := store_seg (r := r) (pc := pc) (f := f) hE h2 (gt r rt2) hG hC' (show off + sz.bytes + sz.bytes ≤ g.2 by omega)
  rw [List.set_set] at h4
  refine ⟨_, _, _, _, m'', ?_, h4, h⟩
  simp only [exec, not_bad hsp, addr_ea, hea, st_get, h1, seg_add, h3, addr_wb, Bool.false_eq_true, ↓reduceIte]; rfl

/-! ### Forms with a decided or named condition, for the executor -/

theorem EX.bcondT {c d} (hc : c.holds f = true) (h : WP E G r (pc + d) f C Q) : EX E G (.bcond c d) r pc f C Q :=
  EX.bcond (fun _ => h) (fun h' => by rw [hc] at h'; cases h')
theorem EX.bcondF {c d} (hc : (c.holds f = true) = False) (h : WP E G r (pc + 4) f C Q) : EX E G (.bcond c d) r pc f C Q :=
  EX.bcond (fun h' => (hc ▸ h').elim) (fun _ => h)
theorem EX.bcondS {c d} {P : Prop} (hc : (c.holds f = true) = P) (h1 : P → WP E G r (pc + d) f C Q)
    (h2 : ¬ P → WP E G r (pc + 4) f C Q) : EX E G (.bcond c d) r pc f C Q :=
  EX.bcond (fun h => h1 (hc ▸ h)) (fun h => h2 (by rw [← hc, h]; simp))
theorem EX.cbzT {nz sf rt d} (hc : czb nz sf (gt r rt) = true) (h : WP E G r (pc + d) f C Q) :
    EX E G (.cbz nz sf rt d) r pc f C Q := EX.cbz (fun _ => h) (fun h' => by rw [hc] at h'; cases h')
theorem EX.cbzF {nz sf rt d} (hc : (czb nz sf (gt r rt) = true) = False) (h : WP E G r (pc + 4) f C Q) :
    EX E G (.cbz nz sf rt d) r pc f C Q := EX.cbz (fun h' => (hc ▸ h').elim) (fun _ => h)
theorem EX.cbzS {nz sf rt d} {P : Prop} (hc : (czb nz sf (gt r rt) = true) = P) (h1 : P → WP E G r (pc + d) f C Q)
    (h2 : ¬ P → WP E G r (pc + 4) f C Q) : EX E G (.cbz nz sf rt d) r pc f C Q :=
  EX.cbz (fun h => h1 (hc ▸ h)) (fun h => h2 (by rw [← hc, h]; simp))
theorem EX.tbzT {nz rt k d} (hc : ((gt r rt).getLsbD k == nz) = true) (h : WP E G r (pc + d) f C Q) :
    EX E G (.tbz nz rt k d) r pc f C Q := EX.tbz (fun _ => h) (fun h' => by rw [hc] at h'; cases h')
theorem EX.tbzF {nz rt k d} (hc : (((gt r rt).getLsbD k == nz) = true) = False) (h : WP E G r (pc + 4) f C Q) :
    EX E G (.tbz nz rt k d) r pc f C Q := EX.tbz (fun h' => (hc ▸ h').elim) (fun _ => h)
theorem EX.tbzS {nz rt k d} {P : Prop} (hc : (((gt r rt).getLsbD k == nz) = true) = P) (h1 : P → WP E G r (pc + d) f C Q)
    (h2 : ¬ P → WP E G r (pc + 4) f C Q) : EX E G (.tbz nz rt k d) r pc f C Q :=
  EX.tbz (fun h => h1 (hc ▸ h)) (fun h => h2 (by rw [← hc, h]; simp))

theorem load_skip {o off : Nat} {s sz : Size} {v x : Word} {m : Mm} (h : o + s.bytes ≤ off ∨ off + sz.bytes ≤ o)
    (hx : m.load sz off = x) : (Mm.wr o s v m).load sz off = x := by
  rw [Mm.load_eq, rdf_wr_ne h, ← Mm.load_eq]; exact hx
theorem load_same {o off : Nat} {s sz : Size} {v : Word} {m : Mm} (h : o = off) (hs : s = sz) :
    (Mm.wr o s v m).load sz off = sz.trunc v := by
  subst h hs; rw [Mm.load_eq, rdf_wr_same]
theorem load_ite {o off : Nat} {v x : Word} {m : Mm} (hx : m.load .b off = x) :
    (Mm.wr o .b v m).load .b off = if o = off then Size.b.trunc v else x := by
  split
  · rename_i h; exact load_same h rfl
  · rename_i h; exact load_skip (by simp only [Size.bytes]; omega) hx

/-- Load from a table in the image at an index that is not known: every place it can read is code or constants. -/
theorem EX.ldrTab (hE : E.Ok img G) {sz k' rt a} {k i : Word} {n : Nat} (hsp : isSp a = true → (r 31).toNat % 16 = 0) (hea : ael a r pc = i + k)
    (hi : i.toNat < n) (hs : i.toNat % sz.bytes = 0)
    (hk : ∀ j < n, j % sz.bytes = 0 → codeHas img (BitVec.ofNat 64 j + k) sz.bytes = true)
    (h : WP E G (st (awb a r r) rt (Ld.val k' sz (img.rom.read sz (i + k)))) (pc + 4) f C Q) :
    EX E G (.ldr sz k' rt a) r pc f C Q := by
  have h2 := hk i.toNat hi hs
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h2
  exact EX.ldrCode hE hsp hea h2 rfl h

/-! ### Acquire, release and exclusive accesses -/

/-- `EX` for an instruction that changes the exclusive monitor. -/
def EXmon (E : Env) (G : List Seg) (i : Instr) (r : Reg → Word) (pc : Word) (f : Flags)
    (C : List Mm) (Q : (Reg → Word) → List Mm → Prop) : Prop :=
  ∀ m, Rep E G C m → ∃ x r' pc' f' C' m', exec E.cfg i (St E.σ r pc f m) = .next (St (E.mon x).σ r' pc' f' m') ∧
    Rep E G C' m' ∧ WP (E.mon x) G r' pc' f' C' Q

theorem WP.exMon (hE : E.Ok img G) {i} (hi : instr img pc = some i) (h : EXmon E G i r pc f C Q) : WP E G r pc f C Q :=
  WP.stepMon hE hi h

theorem not_spBad {rn : Reg} (h : isSp (.off rn 0) = true → (r 31).toNat % 16 = 0) {m} : spBad rn (St E.σ r pc f m) = false :=
  not_bad (a := .off rn 0) h

theorem seg_al {g : Seg} {off n : Nat} (h2 : n ∣ 2 ^ 64) (h : g.1.toNat % n = 0) (h' : off % n = 0) : (g.at off).toNat % n = 0 := by
  simp only [Seg.at, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
  rw [Nat.mod_mod_of_dvd _ h2, Nat.add_mod, h, h']; simp

theorem size_dvd (sz : Size) : sz.bytes ∣ 2 ^ 64 := by cases sz <;> decide

theorem EX.ldar (hE : E.Ok img G) {sz rt rn} {k off : Nat} {g : Seg} {c : Mm} {v : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp (.off rn 0) = true → (r 31).toNat % 16 = 0)
    (hea : r rn = g.at off) (hn : off + sz.bytes ≤ g.2) (hal : g.1.toNat % sz.bytes = 0) (hal' : off % sz.bytes = 0) (hv : c.load sz off = v)
    (h : WP E G (st r rt v) (pc + 4) f C Q) :
    EX E G (.ldar false sz rt rn) r pc f C Q := by
  intro m hm
  refine ⟨_, _, _, _, m, ?_, hm, h⟩
  simp only [exec, not_spBad hsp, show (St E.σ r pc f m).r rn = g.at off from hea, load_seg hE hm hG hC hn, hv, seg_al (size_dvd sz) hal hal',
    ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

theorem EX.stlr (hE : E.Ok img G) {sz rt rn} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp (.off rn 0) = true → (r 31).toNat % 16 = 0)
    (hea : r rn = g.at off) (hn : off + sz.bytes ≤ g.2) (hal : g.1.toNat % sz.bytes = 0) (hal' : off % sz.bytes = 0)
    (h : WP E G r (pc + 4) f (C.set k (.wr off sz (gt r rt) c)) Q) :
    EX E G (.stlr sz rt rn) r pc f C Q := by
  intro m hm
  obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) hE hm (gt r rt) hG hC hn
  refine ⟨_, _, _, _, m', ?_, h2, h⟩
  simp only [exec, not_spBad hsp, show (St E.σ r pc f m).r rn = g.at off from hea, st_get, h1, seg_al (size_dvd sz) hal hal',
    ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl

theorem EXmon.ldxr (hE : E.Ok img G) {sz rt rn} {k off : Nat} {g : Seg} {c : Mm} {v : Word} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp (.off rn 0) = true → (r 31).toNat % 16 = 0)
    (hea : r rn = g.at off) (hn : off + sz.bytes ≤ g.2) (hal : g.1.toNat % sz.bytes = 0) (hal' : off % sz.bytes = 0) (hv : c.load sz off = v)
    (h : WP (E.mon (some (g.at off, sz.bytes))) G (st r rt v) (pc + 4) f C Q) :
    EXmon E G (.ldar true sz rt rn) r pc f C Q := by
  intro m hm
  refine ⟨_, _, _, _, _, m, ?_, hm, h⟩
  simp only [exec, not_spBad hsp, show (St E.σ r pc f m).r rn = g.at off from hea, load_seg hE hm hG hC hn, hv, seg_al (size_dvd sz) hal hal',
    ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

/-- A store-exclusive to the address of the open load-exclusive succeeds. -/
theorem EXmon.stxr (hE : E.Ok img G) {sz rs rt rn} {k off : Nat} {g : Seg} {c : Mm} (hG : G[k]? = some g) (hC : C[k]? = some c)
    (hsp : isSp (.off rn 0) = true → (r 31).toNat % 16 = 0)
    (hea : r rn = g.at off) (hn : off + sz.bytes ≤ g.2) (hal : g.1.toNat % sz.bytes = 0) (hal' : off % sz.bytes = 0)
    (hx : E.σ.excl = some (g.at off, sz.bytes))
    (h : WP (E.mon none) G (st r rs 0) (pc + 4) f (C.set k (.wr off sz (gt r rt) c)) Q) :
    EXmon E G (.stxr sz rs rt rn) r pc f C Q := by
  intro m hm
  obtain ⟨m', h1, h2⟩ := store_seg (r := r) (pc := pc) (f := f) hE hm (gt r rt) hG hC hn
  refine ⟨_, _, _, _, _, m', ?_, h2, h⟩
  simp only [exec, not_spBad hsp, show (St E.σ r pc f m).r rn = g.at off from hea, show (St E.σ r pc f m).excl = _ from hx, st_get, h1,
    seg_al (size_dvd sz) hal hal', ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte, st_set]; rfl

theorem EXmon.clrex (h : WP (E.mon none) G r (pc + 4) f C Q) : EXmon E G .clrex r pc f C Q :=
  fun m hm => ⟨_, _, _, _, _, m, rfl, hm, h⟩

end Arm64.Prove
