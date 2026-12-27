import Arm64.Prove.Attr
import Arm64.Prove.Linear
import Arm64.Prove.Rules
import Std.Data.HashMap
/-! Rewrites for values of registers and conditions, and the simproc for sums. -/
namespace Arm64.Prove

/-- Debug output, to the file that `A64LOG` names. -/
def a64Log (s : Unit → Lean.MetaM String) : Lean.MetaM Unit := do
  if let some f := ← IO.getEnv "A64LOG" then
    let h ← IO.FS.Handle.mk f .append
    h.putStrLn (← s ()); h.flush
open Arm64.Machine

theorem WP.cast {E G r pc f C Q r' f' C'} (hr : r = r') (hf : f = f') (hC : C = C')
    (h : WP E G r' pc f' C' Q) : WP E G r pc f C Q := by subst hr hf hC; exact h

theorem eqHint {α : Type} {a b : α} (h : a = b) : a = b := h

theorem upd_congr {r r' : Reg → Word} {v v' : Word} (k : Reg) (hr : r = r') (hv : v = v') : upd r k v = upd r' k v' := by
  subst hr hv; rfl
theorem subFlags_congr {w : Nat} {a a' b b' : BitVec w} (ha : a = a') (hb : b = b') : subFlags a b (a - b) = subFlags a' b' (a' - b') := by
  subst ha hb; rfl

theorem seg_zero (b : Word) (n : Nat) : b = Seg.at (b, n) 0 := by simp [Seg.at]
theorem seg_sym (b x : Word) (n : Nat) : b + x = Seg.at (b, n) x.toNat := by simp [Seg.at]

theorem holds_ite {c : Cond} {p : Prop} [Decidable p] {f g : Flags} :
    c.holds (if p then f else g) = if p then c.holds f else c.holds g := by split <;> rfl

theorem holds_ite_prop {c : Cond} {p : Prop} [Decidable p] {f g : Flags} {P1 P2 : Prop} (h1 : (c.holds f = true) = P1)
    (h2 : (c.holds g = true) = P2) : (c.holds (if p then f else g) = true) = ((p ∧ P1) ∨ (¬ p ∧ P2)) := by
  subst h1 h2; by_cases h : p <;> simp [h]

/-- CMN with a constant is CMP with its negation. -/
theorem addFlags_neg {w : Nat} (a b : BitVec w) (h0 : b ≠ 0) (h1 : b.toNat ≠ 2 ^ (w - 1)) :
    addFlags a b false (a + b) = subFlags a (-b) (a - -b) := by
  have e : a - -b = a + b := by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  rw [e]
  have hb : 0 < b.toNat := by
    rcases Nat.eq_zero_or_pos b.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have hlt := b.isLt
  cases w with
  | zero => omega
  | succ w =>
  have hn : (-b).toNat = 2 ^ (w + 1) - b.toNat := by rw [BitVec.toNat_neg]; exact Nat.mod_eq_of_lt (by omega)
  have hp : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  have hm : (-b).msb = !b.msb := by
    simp only [Nat.add_sub_cancel] at h1
    rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, hn]; simp only [Nat.add_sub_cancel]
    by_cases h : 2 ^ w ≤ b.toNat <;> simp [h] <;> omega
  simp only [addFlags, subFlags, hm, BitVec.le_def, hn]
  congr 1
  · simp
  · cases a.msb <;> cases b.msb <;> rfl

@[a64_val] theorem setWidth_eq_ofNat {w n : Nat} (x : BitVec w) (k : Nat) (h : w ≤ n) (hk : k < 2 ^ w) :
    (x.setWidth n = BitVec.ofNat n k) = (x = BitVec.ofNat w k) := by
  apply propext
  have : 2 ^ w ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h
  have := x.isLt
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk]
@[a64_val] theorem setWidth_ne_ofNat {w n : Nat} (x : BitVec w) (k : Nat) (h : w ≤ n) (hk : 2 ^ w ≤ k ∧ k < 2 ^ n) :
    (x.setWidth n = BitVec.ofNat n k) = False := by
  apply propext; simp only [iff_false]; intro e
  have := x.isLt
  have := Nat.pow_le_pow_right (n := 2) (by omega) h
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega

@[a64_val] theorem rot0 {w : Nat} (x : BitVec w) : x.rotateRight 0 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_rotateRight, hi]

/-! Fields put together. -/
theorem join {n m k : Nat} (x : BitVec m) (y : BitVec k) (a : Nat) :
    x.setWidth n <<< a ||| y.setWidth n <<< (a + m) = (y ++ x).setWidth n <<< a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h0 : i < a
  · simp [h0, show i < a + m by omega]
  · have h2 : i - a < n := by omega
    by_cases h1 : i - a < m
    · simp [h0, h1, h2, show i < a + m by omega]
    · simp [h0, h1, h2, BitVec.getLsbD_of_ge x (i - a) (by omega), show ¬ i < a + m by omega, show i - (a + m) < n by omega, show i - a - m = i - (a + m) by omega]
theorem join0 {n m k : Nat} (x : BitVec m) (y : BitVec k) :
    x.setWidth n ||| y.setWidth n <<< m = (y ++ x).setWidth n := by simpa using join (n := n) x y 0
theorem join_add {n m k : Nat} (x : BitVec m) (y : BitVec k) :
    x.setWidth n + y.setWidth n <<< m = (y ++ x).setWidth n := by
  rw [← join0]
  apply BitVec.add_eq_or_of_and_eq_zero
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h1 : i < m
  · simp [h1]
  · simp [BitVec.getLsbD_of_ge x i (by omega)]
@[a64_val] theorem shr_app {n m k : Nat} (x : BitVec m) (y : BitVec k) (h : k + m ≤ n) :
    (BitVec.setWidth n (y ++ x)) >>> m = y.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  by_cases h1 : m + i < n
  · simp [h1, show ¬ m + i < m by omega]
  · simp only [h1, decide_false, Bool.false_and]; symm; apply BitVec.getLsbD_of_ge; omega
theorem toNat_app {m k : Nat} (x : BitVec m) (y : BitVec k) : (y ++ x).toNat = y.toNat * 2 ^ m + x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq]
@[a64_val] theorem low_app {m k : Nat} (x : BitVec m) (y : BitVec k) : (y ++ x).setWidth m = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_append, hi]

@[a64_val] theorem ite_eq_lit {w : Nat} (p : Prop) [Decidable p] (a b : BitVec w) (k : Nat) :
    ((if p then a else b) = BitVec.ofNat w k) = ((p ∧ a = BitVec.ofNat w k) ∨ (¬ p ∧ b = BitVec.ofNat w k)) := by
  by_cases h : p <;> simp [h]

@[a64_val] theorem subFlags_c {w : Nat} (a b r : BitVec w) : (subFlags a b r).c = decide (b ≤ a) := rfl
@[a64_val] theorem logicFlags_c {w : Nat} (r : BitVec w) : (logicFlags r).c = false := rfl
@[a64_val] theorem addFlags_c {w : Nat} (a b r : BitVec w) (c : Bool) : (addFlags a b c r).c = decide (2 ^ w ≤ a.toNat + b.toNat + c.toNat) := rfl
@[a64_val] theorem sbcFlags_c {w : Nat} (a b r : BitVec w) (c : Bool) : (sbcFlags a b c r).c = decide (b.toNat + (!c).toNat ≤ a.toNat) := rfl
@[a64_val] theorem ite_c (p : Prop) [Decidable p] (f g : Flags) : (if p then f else g).c = if p then f.c else g.c := by split <;> rfl
/-- Aligned addresses of a segment. -/
theorem align_and {b : Word} {t : Nat} (hb : (b.toNat + t) % 16 = 0) (ht : t % 16 = 0) (k : Nat) :
    (k % 8 = 0 → (b + BitVec.ofNat 64 k) &&& 0xFFFFFFFFFFFFFFF8#64 = b + BitVec.ofNat 64 k) ∧
    (k % 16 = 0 → (b + BitVec.ofNat 64 k) &&& 0xFFFFFFFFFFFFFFF0#64 = b + BitVec.ofNat 64 k) ∧
    (b + BitVec.ofNat 64 k).setWidth 3 = BitVec.ofNat 3 k ∧
    (b + BitVec.ofNat 64 k).setWidth 4 = BitVec.ofNat 4 k ∧
    ∀ c, c < 16 → k % 16 &&& c = 0 → (b + BitVec.ofNat 64 k) ||| BitVec.ofNat 64 c = b + BitVec.ofNat 64 (k + c) := by
  have hi (n : Nat) (hn : n < 64) (x : Word) (h : x.toNat % 2 ^ n = 0) : x &&& (BitVec.allOnes 64 <<< n) = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
    by_cases h1 : i < n
    · have : x.getLsbD i = false := by
        have := Nat.testBit_mod_two_pow x.toNat n i
        rw [h] at this; simp only [h1, decide_true, Bool.true_and, Nat.zero_testBit] at this
        exact this.symm
      simp [this]
    · simp [h1, show i - n < 64 by omega]
  have hs : (b + BitVec.ofNat 64 k).toNat % 16 = k % 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨fun h => hi 3 (by omega) _ (by omega), fun h => hi 4 (by omega) _ (by omega), ?_, ?_, ?_⟩
  rotate_right
  · intro c hc h
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]; symm
    apply BitVec.add_eq_or_of_and_eq_zero
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h1 : (b + BitVec.ofNat 64 k).toNat &&& c = (b + BitVec.ofNat 64 k).toNat % 16 &&& c := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and, show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
      by_cases h4 : i < 4
      · simp [h4]
      · rw [Nat.testBit_lt_two_pow (x := c) (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (n := 2) (i := 4) (j := i) (by omega) (by omega)))]; simp
    rw [h1, hs, h]; rfl
  all_goals
    (apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega)

theorem toNat_up' {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))]
theorem toNat_pair' (hi lo : Half) : (hi ++ lo : BitVec 64).toNat = hi.toNat * 4294967296 + lo.toNat := toNat_app lo hi

theorem field0 (n k : Nat) : n / 1 % k * 1 = n % k := by simp
theorem toNat_field {w : Nat} (x : BitVec w) (a b : Nat) (h : a + b ≤ w) :
    (x &&& BitVec.ofNat w ((2 ^ a - 1) * 2 ^ b)).toNat = x.toNat / 2 ^ b % 2 ^ a * 2 ^ b := by
  have hlt : (2 ^ a - 1) * 2 ^ b < 2 ^ w := by
    have h1 : (2 ^ a - 1) * 2 ^ b < 2 ^ a * 2 ^ b :=
      Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos a; omega) (Nat.two_pow_pos b)
    rw [← Nat.pow_add] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h1 : b ≤ i
  · simp [h1, Nat.sub_add_cancel h1, Bool.and_comm]
  · simp [h1]
theorem toNat_ror {w : Nat} (x : BitVec w) (r : Nat) (h : r < w) :
    (x.rotateRight r).toNat = x.toNat / 2 ^ r + x.toNat % 2 ^ r * 2 ^ (w - r) := by
  have hx := x.isLt
  have hp : 2 ^ r * 2 ^ (w - r) = 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
  have hd : x.toNat / 2 ^ r < 2 ^ (w - r) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), Nat.mul_comm, hp]; exact hx
  have e : (x.rotateRight r).toNat = x.toNat % 2 ^ r * 2 ^ (w - r) + x.toNat / 2 ^ r := by
    rw [BitVec.rotateRight_def, BitVec.toNat_or, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    have e1 : x.toNat * 2 ^ (w - r) % 2 ^ w = x.toNat % 2 ^ r * 2 ^ (w - r) := by
      rw [← hp, Nat.mul_mod_mul_right]
    rw [e1, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hd]
  rw [e, Nat.add_comm]
theorem ext_low {k m s l : Nat} (y : BitVec k) (x : BitVec m) (h : s + l ≤ m) : (y ++ x).extractLsb' s l = x.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; rw [ite_eq_left (by omega)]
theorem ext_high {k m s l : Nat} (y : BitVec k) (x : BitVec m) (h : m ≤ s) : (y ++ x).extractLsb' s l = y.extractLsb' (s - m) l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  rw [ite_eq_right (by omega)]; congr 1; omega
theorem ext_all {m : Nat} (x : BitVec m) : x.extractLsb' 0 m = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
theorem ext_up {w n s l : Nat} (x : BitVec w) (h : s + l ≤ n) : (x.setWidth n).extractLsb' s l = x.extractLsb' s l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show s + i < n by omega]
attribute [a64_val] BitVec.setWidth_and BitVec.setWidth_or BitVec.setWidth_xor
attribute [a64_val] ext_low ext_high ext_all ext_up
@[a64_val] theorem ext_zero {w l : Nat} (x : BitVec w) : x.extractLsb' 0 l = x.setWidth l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
@[a64_val] theorem ext_ext {w s l s' l' : Nat} (x : BitVec w) (h : s' + l' ≤ l) : (x.extractLsb' s l).extractLsb' s' l' = x.extractLsb' (s + s') l' := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show s' + i < l by omega, Nat.add_assoc]
@[a64_val] theorem set_ext {w s l k : Nat} (x : BitVec w) (h : k ≤ l) : (x.extractLsb' s l).setWidth k = x.extractLsb' s k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, show i < l by omega]
/-- Two neighbouring fields of one word. -/
theorem ext_join {w s l k : Nat} (x : BitVec w) : x.extractLsb' (s + l) k ++ x.extractLsb' s l = x.extractLsb' s (k + l) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : i < l
  · simp [h]
  · simp [h, show i - l < k by omega, show s + l + (i - l) = s + i by omega]
theorem ext_join0 {w l k : Nat} (x : BitVec w) : x.extractLsb' l k ++ x.setWidth l = x.setWidth (k + l) := by
  have := ext_join (s := 0) (l := l) (k := k) x; simpa [ext_zero] using this

/-! The low half of a 64-bit value. -/
section
variable (x y : Word)
@[a64_val] theorem lo_add : (x + y).setWidth 32 = x.setWidth 32 + y.setWidth 32 := BitVec.setWidth_add _ _ (by omega)
@[a64_val] theorem lo_mul : (x * y).setWidth 32 = x.setWidth 32 * y.setWidth 32 := BitVec.setWidth_mul _ _ (by omega)
@[a64_val] theorem lo_neg : (-x).setWidth 32 = -x.setWidth 32 := by
  have h := lo_mul (-1#64) x
  rw [BitVec.neg_mul, BitVec.one_mul] at h; rw [h, show (-1#64).setWidth 32 = -1#32 from rfl, BitVec.neg_mul, BitVec.one_mul]
@[a64_val] theorem lo_sub : (x - y).setWidth 32 = x.setWidth 32 - y.setWidth 32 := by
  rw [BitVec.sub_eq_add_neg, lo_add, lo_neg, ← BitVec.sub_eq_add_neg]
@[a64_val] theorem lo_not : (~~~x).setWidth 32 = ~~~x.setWidth 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
@[a64_val] theorem lo_shl (k : Nat) : (x <<< k).setWidth 32 = x.setWidth 32 <<< k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega, show i - k < 32 by omega]
@[a64_val] theorem lo_shr (k : Nat) (_ : k + 32 ≤ 64) : (x >>> k).setWidth 32 = x.extractLsb' k 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
end
@[a64_val] theorem lo_sext {w : Nat} (x : BitVec w) : (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and, show i < 64 by omega]
@[a64_val] theorem sext_same {w : Nat} (x : BitVec w) : x.signExtend w = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, BitVec.getLsbD_signExtend]
@[a64_val] theorem setWidth_ite {w n : Nat} (p : Prop) [Decidable p] (a b : BitVec w) : (if p then a else b).setWidth n = if p then a.setWidth n else b.setWidth n := by
  split <;> rfl
@[a64_val] theorem setWidth_trunc {w n k : Nat} (x : BitVec w) (h : k ≤ n) : (x.setWidth n).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < n by omega]

/-! Conditions on a zero-extended value. -/
section
variable {w n : Nat} (x y : BitVec w)
@[a64_val] theorem up_num (h : w ≤ n) : (x.setWidth n).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) h))]
@[a64_val] theorem up_eq (h : w ≤ n) : (x.setWidth n = y.setWidth n) = (x = y) := by
  rw [← BitVec.toNat_inj, up_num x h, up_num y h, BitVec.toNat_inj]
@[a64_val] theorem up_lt (h : w ≤ n) : (x.setWidth n < y.setWidth n) = (x < y) := by simp only [BitVec.lt_def, up_num _ h]
@[a64_val] theorem up_le (h : w ≤ n) : (x.setWidth n ≤ y.setWidth n) = (x ≤ y) := by simp only [BitVec.le_def, up_num _ h]
theorem lit_num {k : Nat} (h : w ≤ n) (hk : k < 2 ^ w) : (BitVec.ofNat n k).toNat = k ∧ (BitVec.ofNat w k).toNat = k := by
  have := Nat.pow_le_pow_right (n := 2) (by omega) h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk⟩
@[a64_val] theorem up_lt_lit (k : Nat) (h : w ≤ n) (hk : k < 2 ^ w) : (x.setWidth n < BitVec.ofNat n k) = (x < BitVec.ofNat w k) := by
  simp only [BitVec.lt_def, up_num _ h, lit_num h hk]
@[a64_val] theorem up_le_lit (k : Nat) (h : w ≤ n) (hk : k < 2 ^ w) : (x.setWidth n ≤ BitVec.ofNat n k) = (x ≤ BitVec.ofNat w k) := by
  simp only [BitVec.le_def, up_num _ h, lit_num h hk]
@[a64_val] theorem lit_lt_up (k : Nat) (h : w ≤ n) (hk : k < 2 ^ w) : (BitVec.ofNat n k < x.setWidth n) = (BitVec.ofNat w k < x) := by
  simp only [BitVec.lt_def, up_num _ h, lit_num h hk]
@[a64_val] theorem lit_le_up (k : Nat) (h : w ≤ n) (hk : k < 2 ^ w) : (BitVec.ofNat n k ≤ x.setWidth n) = (BitVec.ofNat w k ≤ x) := by
  simp only [BitVec.le_def, up_num _ h, lit_num h hk]
end
theorem bit_tt {w : Nat} (x : BitVec w) (i : Nat) : (x.getLsbD i = true) = (x.toNat / 2 ^ i % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp
theorem bit_ff {w : Nat} (x : BitVec w) (i : Nat) : (x.getLsbD i = false) = (x.toNat / 2 ^ i % 2 = 0) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp
attribute [a64_val] bit_tt bit_ff
/-- A tested bit, as a number. -/
@[a64_val] theorem bit_eq {w : Nat} (x : BitVec w) (i : Nat) (b : Bool) : ((x.getLsbD i == b) = true) = (if b = true then x.toNat / 2 ^ i % 2 = 1 else x.toNat / 2 ^ i % 2 = 0) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have := Nat.mod_two_eq_zero_or_one (x.toNat / 2 ^ i)
  cases b <;> simp
@[a64_val] theorem ext_shr {w s l r : Nat} (x : BitVec w) : (x >>> r).extractLsb' s l = x.extractLsb' (r + s) l := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_extractLsb', hi, Nat.add_assoc]
theorem set_low {w : Nat} (x : BitVec w) : x.setWidth 8 = x.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi]
theorem ofNat_byte (n : Nat) (x : Byte) (h : n % 256 = x.toNat) : BitVec.ofNat 8 n = x := by
  apply BitVec.eq_of_toNat_eq; simpa using h

theorem set_app {k m n : Nat} (y : BitVec k) (x : BitVec m) (h : n ≤ m) : (y ++ x).setWidth n = x.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]; rw [ite_eq_left (by omega)]
theorem shr_app' {n k m r : Nat} (y : BitVec k) (x : BitVec m) (h : k + m ≤ n) (hr : m ≤ r) :
    ((y ++ x).setWidth n) >>> r = (y.setWidth n) >>> (r - m) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), show r - m + i = r + i - m by omega]
  by_cases h1 : r + i < n
  · simp [h1, show r + i - m < n by omega]
  · simp only [h1, decide_false, Bool.false_and]; symm; rw [BitVec.getLsbD_of_ge y _ (by omega), Bool.and_false]
theorem shr_self {n : Nat} (a : BitVec n) (r : Nat) : a >>> r = (a.setWidth n) >>> r := by rw [BitVec.setWidth_eq]

theorem mul_bound {m n : Nat} (x : BitVec m) (y : BitVec n) : x.toNat * y.toNat ≤ (2 ^ m - 1) * (2 ^ n - 1) :=
  Nat.mul_le_mul (Nat.le_sub_one_of_lt x.isLt) (Nat.le_sub_one_of_lt y.isLt)
theorem toNat_ite {w : Nat} (p : Prop) [Decidable p] (a b : BitVec w) : (if p then a else b).toNat = if p then a.toNat else b.toNat := by
  split <;> rfl

theorem zero_ne (x : Word) : (0 = x) = (x = 0#64) := propext eq_comm
theorem lit_eq (k : Nat) (x : Word) : (BitVec.ofNat 64 k = x) = (x = BitVec.ofNat 64 k) := propext eq_comm

theorem and_mask {w : Nat} (n : Nat) (x : BitVec w) (h : n ≤ w) : x &&& BitVec.ofNat w (2 ^ n - 1) = (x.setWidth n).setWidth w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have := ones_bit (n := w) (k := n) (i := i) h
  simp only [ones] at this
  simp only [BitVec.getLsbD_and, this, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]; exact Bool.and_comm _ _
/-- A mask that keeps all bits of the narrower value. -/
theorem mask_all {k n : Nat} (y : BitVec k) (m : BitVec n) (h : m.setWidth k = BitVec.allOnes k) (hk : k ≤ n) : y.setWidth n &&& m = y.setWidth n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h1 : i < k
  · have := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_setWidth, h1, decide_true, Bool.true_and, BitVec.getLsbD_allOnes] at this
    rw [this, Bool.and_true]
  · rw [BitVec.getLsbD_of_ge y i (by omega), Bool.false_and]
/-- A mask that keeps no bit of the narrower value. -/
theorem mask_none {k n : Nat} (y : BitVec k) (m : BitVec n) (h : m.setWidth k = 0#k) : y.setWidth n &&& m = 0#n := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
  by_cases h1 : i < k
  · have := congrArg (·.getLsbD i) h; simp only [BitVec.getLsbD_setWidth, h1, decide_true, Bool.true_and, BitVec.getLsbD_zero] at this
    rw [this, Bool.and_false]
  · rw [BitVec.getLsbD_of_ge y i (by omega), Bool.false_and]

@[a64_val] theorem setWidth_low {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).setWidth w = x := by
  apply BitVec.eq_of_toNat_eq
  have h1 := x.isLt; have := Nat.pow_le_pow_right (n := 2) (by omega) h
  simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega), Nat.mod_eq_of_lt h1]
@[a64_val] theorem setWidth_up {w n k : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).setWidth k = x.setWidth k := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt; have := Nat.pow_le_pow_right (n := 2) (by omega) h
  simp only [BitVec.toNat_setWidth]; rw [Nat.mod_eq_of_lt (a := x.toNat) (by omega)]
@[a64_val] theorem extract_setWidth_low {w n : Nat} (x : BitVec w) (h : w ≤ n) : (x.setWidth n).extractLsb' 0 w = x := by
  have e : (x.setWidth n).extractLsb' 0 w = (x.setWidth n).setWidth w := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.extractLsb'_toNat]
  rw [e]; exact setWidth_low x h

attribute [a64_val] BitVec.setWidth_eq BitVec.and_self BitVec.or_self BitVec.and_zero BitVec.zero_and BitVec.or_zero BitVec.zero_or
  BitVec.xor_zero BitVec.zero_xor BitVec.xor_self BitVec.shiftLeft_zero BitVec.ushiftRight_zero BitVec.sshiftRight_zero
  BitVec.add_zero BitVec.zero_add BitVec.mul_one BitVec.one_mul BitVec.mul_zero BitVec.zero_mul BitVec.sub_zero
  BitVec.extractLsb'_append_eq_left BitVec.extractLsb'_append_eq_right
  decide_eq_true_eq Bool.not_eq_true' decide_eq_false_iff_not Bool.not_eq_true Bool.not_eq_false Bool.not_not
  Bool.and_eq_true Bool.or_eq_true Bool.not_true Bool.not_false ite_true ite_false ite_self beq_iff_eq bne_iff_ne
  Bool.true_and Bool.and_true Bool.false_and Bool.and_false Bool.or_true Bool.true_or Bool.or_false Bool.false_or
  not_true_eq_false not_false_eq_true ne_eq eq_self
  Decidable.not_not and_self true_and and_true false_and and_false or_true true_or or_false false_or
  decide_true decide_false beq_self_eq_true Bool.decide_eq_true Bool.false_eq_true Bool.decide_eq_false
  Nat.mod_mod

end Arm64.Prove

namespace Arm64.Prove
open Lean Meta Simp Arm64.Machine

theorem word_cancel' {w : Nat} (x y : BitVec w) : x - (x - y) = y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]

/-! ### Sums -/

structure LinSt where
  atoms : Array Expr := #[]
  /-- Shifts that are read as products. -/
  opened : Array Expr := #[]

def bvTy (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkNatLit w)
def litW (w n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
/-- A 64-bit literal. -/
def wordLit (n : Nat) : Expr := litW 64 n

/-- The number of a literal of any width. -/
def wordLit? (e : Expr) : Option Nat :=
  if e.isAppOfArity ``BitVec.ofNat 2 then
    match e.appFn!.appArg!.nat?, e.appArg!.nat? with
    | some w, some n => some (n % 2 ^ w)
    | _, _ => none
  else if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.isConstOf ``Word then
    e.appFn!.appArg!.rawNatLit?.map (· % 2 ^ 64)
  else if e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appFn!.appArg!.isAppOf ``BitVec then
    match e.appFn!.appFn!.appArg!.appArg!.nat?, e.appFn!.appArg!.rawNatLit? with
    | some w, some n => some (n % 2 ^ w)
    | _, _ => none
  else none

/-- Width of the type `BitVec w`, `Word`, `Half`. -/
def tyWidth? (ty : Expr) : Option Nat :=
  if ty.isAppOfArity ``BitVec 1 then ty.appArg!.nat? <|> ty.appArg!.rawNatLit?
  else if ty.isConstOf ``Word then some 64 else if ty.isConstOf ``Half then some 32 else if ty.isConstOf ``Byte then some 8 else none
def widthOf? (e : Expr) : MetaM (Option Nat) := do
  let ty ← inferType e
  match tyWidth? ty with
  | some w => return some w
  | none => return tyWidth? (← whnfR ty)

/-- Deep term, and its coefficients (constant, atoms). -/
partial def parseLin (e : Expr) : StateM LinSt Expr := do
  if let some n := wordLit? e then return mkApp (mkConst ``Lin.lit) (mkNatLit n)
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return mkApp2 (mkConst ``Lin.add) (← parseLin a) (← parseLin b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return mkApp2 (mkConst ``Lin.sub) (← parseLin a) (← parseLin b)
  | (``Neg.neg, #[_, _, a]) => return mkApp (mkConst ``Lin.neg) (← parseLin a)
  | (``Complement.complement, #[_, _, a]) => return mkApp (mkConst ``Lin.not) (← parseLin a)
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    if let some n := wordLit? a then return mkApp2 (mkConst ``Lin.mul) (← parseLin b) (mkNatLit n)
    else atom e
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) =>
    if (← get).opened.contains e then return mkApp2 (mkConst ``Lin.shl) (← parseLin a) (mkNatLit (k.nat?.getD 0)) else atom e
  | _ => atom e
where
  atom (e : Expr) : StateM LinSt Expr := do
    let s ← get
    match s.atoms.findIdx? (· == e) with
    | some i => return mkApp (mkConst ``Lin.atom) (mkNatLit i)
    | none => set { s with atoms := s.atoms.push e }; return mkApp (mkConst ``Lin.atom) (mkNatLit s.atoms.size)

/-- Coefficients modulo `2 ^ w` of a term with `n` atoms. -/
partial def polyOf (e : Expr) (n : Nat) (w : Nat := 64) : Array Nat :=
  let m := 2 ^ w
  let z := Array.replicate (n + 1) 0
  let nat (e : Expr) := e.rawNatLit?.getD (e.nat?.getD 0)
  match e.getAppFnArgs with
  | (``Lin.atom, #[i]) => z.set! (nat i + 1) (1 % m)
  | (``Lin.lit, #[k]) => z.set! 0 (nat k % m)
  | (``Lin.add, #[a, b]) => Array.zipWith (fun x y => (x + y) % m) (polyOf a n w) (polyOf b n w)
  | (``Lin.sub, #[a, b]) => Array.zipWith (fun x y => (x + (m - y)) % m) (polyOf a n w) (polyOf b n w)
  | (``Lin.neg, #[a]) => (polyOf a n w).map fun x => (m - x) % m
  | (``Lin.not, #[a]) => let p := (polyOf a n w).map fun x => (m - x) % m; p.set! 0 ((p[0]! + m - 1) % m)
  | (``Lin.mul, #[a, k]) => (polyOf a n w).map fun x => x * nat k % m
  | (``Lin.shl, #[a, k]) => (polyOf a n w).map fun x => x * (2 ^ nat k % m) % m
  | _ => z

def wordTy : Expr := bvTy 64
def bBin (w : Nat) (inst op : Name) (hop : Name) (a b : Expr) : Expr :=
  mkApp6 (mkConst hop [0, 0, 0]) (bvTy w) (bvTy w) (bvTy w)
    (mkApp2 (mkConst inst [0]) (bvTy w) (mkApp (mkConst op) (mkNatLit w))) a b
def bAdd (w : Nat) (a b : Expr) : Expr := bBin w ``instHAdd ``BitVec.instAdd ``HAdd.hAdd a b
def bSub (w : Nat) (a b : Expr) : Expr := bBin w ``instHSub ``BitVec.instSub ``HSub.hSub a b
def bMul (w : Nat) (a b : Expr) : Expr := bBin w ``instHMul ``BitVec.instMul ``HMul.hMul a b
def bNeg (w : Nat) (a : Expr) : Expr := mkApp3 (mkConst ``Neg.neg [0]) (bvTy w) (mkApp (mkConst ``BitVec.instNeg) (mkNatLit w)) a
def wAdd := bAdd 64

/-- Canonical sum: atoms with small coefficients, then those that are subtracted, constant last. -/
def buildLin (atoms : Array Expr) (p : Array Nat) (w : Nat := 64) : Expr := Id.run do
  let m := 2 ^ w
  let order := (Array.range atoms.size).qsort fun i j => Expr.lt atoms[i]! atoms[j]!
  let mut acc : Option Expr := none
  for i in order do
    let c := p[i + 1]!
    if c != 0 && 2 * c < m || c == 1 then
      let t := if c == 1 then atoms[i]! else bMul w (litW w c) atoms[i]!
      acc := some (match acc with | none => t | some a => bAdd w a t)
  let mut k := p[0]!
  for i in order do
    let c := p[i + 1]!
    if 2 * c ≥ m && c != 1 then
      let c := m - c
      let t := if c == 1 then atoms[i]! else bMul w (litW w c) atoms[i]!
      match acc with
      | none => if k == 0 then acc := some (bNeg w t) else acc := some (bSub w (litW w k) t); k := 0
      | some a => acc := some (bSub w a t)
  match acc with
  | none => return litW w k
  | some a => return if k == 0 then a else bAdd w a (litW w k)

/-- The outermost subterms of `e` that are in `cand`. -/
partial def occurring (cand : Std.HashSet ExprStructEq) (e : Expr) : Array Expr :=
  ((go e).run ({}, #[])).2.2
where
  go (e : Expr) : StateM (Std.HashSet ExprStructEq × Array Expr) Unit := do
    match e with
    | .app .. =>
      if (← get).1.contains ⟨e⟩ then return
      modify fun s => (s.1.insert ⟨e⟩, s.2)
      if cand.contains ⟨e⟩ then modify fun s => (s.1, s.2.push e) else goApp e
    | .lam _ d b _ | .forallE _ d b _ => go d; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => return
  goApp (e : Expr) : StateM (Std.HashSet ExprStructEq × Array Expr) Unit := do
    match e with
    | .app f a => goApp f; go a
    | e => go e

/-- Work on `raw` with the values `vals` replaced by variables: `mk` gives `new` and a proof of `raw = new` there.
The kernel then never has to look inside a value, where a condition on unknown words could make evaluation explode. -/
def absEq {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m] (vals : Array Expr) (raw : Expr)
    (mk : (Expr → Expr) → Expr → m (Expr × Expr)) : m (Expr × Expr) := do
  let mut seen : Std.HashMap ExprStructEq Nat := {}
  let mut vs := #[]
  let mut cand : Std.HashSet ExprStructEq := {}
  for v in vals do unless v.isFVar do cand := cand.insert ⟨v⟩
  -- only the values that occur
  for v in occurring cand raw do
    if seen.contains ⟨v⟩ then continue
    seen := seen.insert ⟨v⟩ vs.size; vs := vs.push v
  let seen' := seen
  let decls : Array (Name × (Array Expr → m Expr)) := vs.mapIdx fun i v =>
    (Name.mkSimple s!"v{i}", fun _ => liftM (inferType v : MetaM Expr))
  let vs' := vs
  withLocalDeclsD decls fun xs => do
    let sub (e : Expr) := e.replace fun t => if t.isApp then (seen'[(⟨t⟩ : ExprStructEq)]?).map (xs[·]!) else none
    let raw' := sub raw
    let (new', pf) ← mk sub raw'
    let r : Expr × Expr ← liftM (do
      let body := mkApp4 (mkConst ``eqHint) (← inferType new') raw' new' pf
      return (new'.replaceFVars xs vs', mkAppN (← mkLambdaFVars xs body) vs') : MetaM (Expr × Expr))
    return r

/-- Proof that two sums of words of width `w` are equal, if they are. -/
def linEq? (a b : Expr) (w : Nat := 64) (opened : Array Expr := #[]) : MetaM (Option Expr) := do
  let ((la, lb), s) := (do let x ← parseLin a; let y ← parseLin b; return (x, y) : StateM LinSt (Expr × Expr)).run { opened }
  if polyOf la s.atoms.size w != polyOf lb s.atoms.size w then return none
  let vals := s.atoms.filter (·.isApp)
  let rfl' := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let (_, h) ← absEq (m := MetaM) vals a fun sub _ => do
    let ρ ← mkListLit (bvTy w) (s.atoms.map sub).toList
    return (sub b, mkAppN (mkConst ``Lin.eq) #[mkNatLit w, mkNatLit (2 ^ w), ρ, la, lb, rfl', rfl'])
  return some h

/-- Shifts that meet the word they shift in the same sum, or that shift a sum. -/
def shiftsIn (e : Expr) : Array Expr := Id.run do
  let mut opened := #[]
  for _ in [0:3] do
    let (_, s) := (parseLin e).run { opened }
    let base (t : Expr) : Expr := match t.getAppFnArgs with
      | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, k]) => if k.nat?.isSome then a else t
      | _ => t
    let bs := s.atoms.map base
    let mut new := #[]
    for (t, b) in s.atoms.zip bs do
      if t == b then continue
      let sum := match b.getAppFn.constName? with
        | some n => [``HAdd.hAdd, ``HSub.hSub, ``Neg.neg].contains n || (n == ``HMul.hMul && (wordLit? b.appFn!.appArg!).isSome)
        | none => false
      if sum || (bs.filter (· == b)).size > 1 then new := new.push t
    if new.isEmpty then break
    opened := opened ++ new
  return opened

def linNorm (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some w ← widthOf? e | return none
  if w == 0 then return none
  let (l0, s0) := (parseLin e).run {}
  let opened := if s0.atoms.any (·.isAppOfArity ``HShiftLeft.hShiftLeft 6) && !(e.isAppOf ``HMul.hMul) then shiftsIn e else #[]
  let (l, s) := if opened.isEmpty then (l0, s0) else (parseLin e).run { opened }
  let e' := buildLin s.atoms (polyOf l s.atoms.size w) w
  if e' == e then return none
  let some h ← linEq? e e' w opened | return none
  return some (e', h)

simproc_decl linAdd ((_ + _ : BitVec _)) := fun e => do
  let some (e', h) ← linNorm e | return .continue
  return .done { expr := e', proof? := h }
simproc_decl linSub ((_ - _ : BitVec _)) := fun e => do
  let some (e', h) ← linNorm e | return .continue
  return .done { expr := e', proof? := h }
simproc_decl linNeg ((-_ : BitVec _)) := fun e => do
  let some (e', h) ← linNorm e | return .continue
  return .done { expr := e', proof? := h }

theorem eq_shift {w : Nat} {t k c v : BitVec w} (h : k - c = v) : (t + c = k) = (t = v) := by
  subst h; apply propext; constructor
  · intro h; rw [← h, BitVec.add_sub_cancel]
  · intro h; rw [h, BitVec.sub_add_cancel]
theorem eq_flip {w : Nat} {t k c v : BitVec w} (h : c - k = v) : (c - t = k) = (t = v) := by
  subst h; apply propext; constructor
  · intro h; rw [← h, word_cancel']
  · intro h; rw [h, word_cancel']
theorem eq_neg {w : Nat} {t k v : BitVec w} (h : -k = v) : (-t = k) = (t = v) := by
  subst h; apply propext; constructor
  · intro h; rw [← h, BitVec.neg_neg]
  · intro h; rw [h, BitVec.neg_neg]
/-- An equation of a sum with a constant and a constant. -/
simproc_decl eqLin ((_ : BitVec _) = _) := fun e => do
  let_expr Eq _ a b := e | return .continue
  let some k := wordLit? b | return .continue
  if (wordLit? a).isSome then return .continue
  let some w ← widthOf? a | return .continue
  let m := 2 ^ w
  let give (n : Name) (t : Expr) (v : Nat) (lhs : Expr) : SimpM Simp.Step := do
    let vE := litW w v
    let h ← mkAppOptM n #[none, some t, some b, none, none, some (← mkExpectedTypeHint (← mkEqRefl vE) (← mkEq lhs vE))]
    let new ← mkEq t vE
    return .visit { expr := new, proof? := some (mkExpectedPropHint h (← mkEq e new)) }
  match a.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, t, c]) =>
    let some c' := wordLit? c | return .continue
    give ``eq_shift t ((k + m - c') % m) (bSub w b c)
  | (``HSub.hSub, #[_, _, _, _, c, t]) =>
    let some c' := wordLit? c | return .continue
    give ``eq_flip t ((c' + m - k) % m) (bSub w c b)
  | (``Neg.neg, #[_, _, t]) =>
    let vE := litW w ((m - k) % m)
    let h ← mkAppOptM ``eq_neg #[none, some t, some b, none, some (← mkExpectedTypeHint (← mkEqRefl vE) (← mkEq (bNeg w b) vE))]
    let new ← mkEq t vE
    return .visit { expr := new, proof? := some (mkExpectedPropHint h (← mkEq e new)) }
  | _ => return .continue

/-- `y ++ x` with its widths (of `y`, of `x`). -/
def appParts? (e : Expr) : Option (Nat × Nat × Expr × Expr) := do
  let #[a, b, _, _, y, x] := e.getAppArgs | none
  guard (e.isAppOf ``HAppend.hAppend)
  guard (a.isAppOf ``BitVec && b.isAppOf ``BitVec)
  return (← a.appArg!.nat?, ← b.appArg!.nat?, y, x)

def leDec (a b : Nat) : MetaM Expr := do
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit a) (mkNatLit b) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true))

/-- A bit field that lies in one part of an append. -/
simproc_decl extApp (BitVec.extractLsb' _ _ _) := fun e => do
  let_expr BitVec.extractLsb' _ s l a := e | return .continue
  let (some s, some l) := (s.nat?, l.nat?) | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  if s + l ≤ m then
    let new := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit m) (mkNatLit s) (mkNatLit l) x
    let h := mkAppN (mkConst ``ext_low) #[mkNatLit k, mkNatLit m, mkNatLit s, mkNatLit l, y, x, ← leDec (s + l) m]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }
  if m ≤ s then
    let new := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit k) (mkNatLit (s - m)) (mkNatLit l) y
    let h := mkAppN (mkConst ``ext_high) #[mkNatLit k, mkNatLit m, mkNatLit s, mkNatLit l, y, x, ← leDec m s]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }
  return .continue

/-- The low part of an append by truncation. -/
simproc_decl setApp (BitVec.setWidth _ _) := fun e => do
  let_expr BitVec.setWidth _ n a := e | return .continue
  let some n := n.nat? | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  if n ≤ m then
    let new := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit m) (mkNatLit n) x
    let h := mkAppN (mkConst ``set_app) #[mkNatLit k, mkNatLit m, mkNatLit n, y, x, ← leDec n m]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }
  return .continue

/-- Number of an append. -/
simproc_decl natApp (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat _ a := e | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  let new ← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkApp2 (mkConst ``BitVec.toNat) (mkNatLit k) y, mkNatLit (2 ^ m)],
    mkApp2 (mkConst ``BitVec.toNat) (mkNatLit m) x]
  let h := mkAppN (mkConst ``toNat_app) #[mkNatLit m, mkNatLit k, x, y]
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

theorem bit_low {k m i : Nat} (y : BitVec k) (x : BitVec m) (h : i < m) : (y ++ x).getLsbD i = x.getLsbD i := by
  rw [BitVec.getLsbD_append]; simp [h]
theorem bit_high {k m i : Nat} (y : BitVec k) (x : BitVec m) (h : m ≤ i) : (y ++ x).getLsbD i = y.getLsbD (i - m) := by
  rw [BitVec.getLsbD_append]; simp [Nat.not_lt.2 h]
/-- A bit of an append. -/
simproc_decl bitApp (BitVec.getLsbD _ _) := fun e => do
  let_expr BitVec.getLsbD _ a i := e | return .continue
  let some n := i.nat? | return .continue
  let some (k, m, y, x) := appParts? a | return .continue
  let (h, new) ← if n < m then
      pure (mkAppN (mkConst ``bit_low) #[mkNatLit k, mkNatLit m, i, y, x, ← mkDecideProof (← mkAppM ``LT.lt #[i, mkNatLit m])],
        mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit m) x i)
    else pure (mkAppN (mkConst ``bit_high) #[mkNatLit k, mkNatLit m, i, y, x, ← leDec m n],
        mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit k) y (mkNatLit (n - m)))
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

/-- A bit of a literal. -/
simproc_decl bitLit (BitVec.getLsbD _ _) := fun e => do
  let_expr BitVec.getLsbD _ a i := e | return .continue
  let some n := i.nat? | return .continue
  let some ⟨_, v⟩ ← getBitVecValue? a | return .continue
  let r := toExpr (v.toNat.testBit n)
  return .done { expr := r, proof? := some (← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) r) (← mkEq e r)) }

/-- An append as a word, shifted right. -/
simproc_decl shrApp (_ >>> _) := fun e => do
  let_expr HShiftRight.hShiftRight _ _ _ _ a r := e | return .continue
  let some r := r.nat? | return .continue
  let_expr BitVec.setWidth _ nE b := a |
    let some (k, m, y, x) := appParts? a | return .continue
    let n := k + m
    if r < m then return .continue
    let new ← mkAppM ``HShiftRight.hShiftRight #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit k) (mkNatLit n) y, mkNatLit (r - m)]
    let h := mkAppN (mkConst ``shr_app') #[mkNatLit n, mkNatLit k, mkNatLit m, mkNatLit r, y, x, ← leDec (k + m) n, ← leDec m r]
    return .visit { expr := new, proof? := some (← mkExpectedTypeHint (← mkEqTrans (← mkExpectedTypeHint (← mkAppM ``shr_self #[a, mkNatLit r]) (← mkEq e (← mkAppM ``HShiftRight.hShiftRight #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit n) (mkNatLit n) a, mkNatLit r]))) h) (← mkEq e new)) }
  let some n := nE.nat? | return .continue
  let some (k, m, y, x) := appParts? b | return .continue
  if k + m > n || r < m then return .continue
  let new ← mkAppM ``HShiftRight.hShiftRight #[mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit k) (mkNatLit n) y, mkNatLit (r - m)]
  let h := mkAppN (mkConst ``shr_app') #[mkNatLit n, mkNatLit k, mkNatLit m, mkNatLit r, y, x, ← leDec (k + m) n, ← leDec m r]
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint h (← mkEq e new)) }

def bvSet (n w : Nat) (a : Expr) : Expr := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit w) (mkNatLit n) a
def bvAppend (n k : Nat) (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (bvTy n) (bvTy k) (bvTy (n + k)) (mkApp2 (mkConst ``BitVec.instHAppendHAddNat) (mkNatLit n) (mkNatLit k)) a b

/-- `x.setWidth n <<< a` as width of `x`, `x` and `a`. -/
def field? (e : Expr) : Option (Nat × Expr × Nat) := do
  let one (e : Expr) : Option (Nat × Expr) := do
    let_expr BitVec.setWidth w _ x := e | none
    return (← w.nat?, x)
  if let some (w, x) := one e then return (w, x, 0)
  let_expr HShiftLeft.hShiftLeft _ _ _ _ y a := e | none
  let (w, x) ← one y
  return (w, x, ← a.nat?)

/-- `x ||| y` for neighbouring fields as one field, with the proof. -/
def joinTwo (n : Nat) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (m, x, i) := field? a | return none
  let some (k, y, j) := field? b | return none
  unless j == i + m && m > 0 && k + j ≤ n do return none
  let or ← mkAppM ``HOr.hOr #[a, b]
  let app := bvSet n (k + m) (bvAppend k m y x)
  if i == 0 then
    return some (app, mkExpectedPropHint (mkAppN (mkConst ``join0) #[mkNatLit n, mkNatLit m, mkNatLit k, x, y]) (← mkEq or app))
  let new ← mkAppM ``HShiftLeft.hShiftLeft #[app, mkNatLit i]
  return some (new, mkExpectedPropHint (mkAppN (mkConst ``join) #[mkNatLit n, mkNatLit m, mkNatLit k, x, y, mkNatLit i]) (← mkEq or new))
/-- As `joinTwo`, in either order. -/
def joinAny (n : Nat) (a b : Expr) : MetaM (Option (Expr × Expr)) := do
  if let some r ← joinTwo n a b then return some r
  let some (new, h) ← joinTwo n b a | return none
  return some (new, ← mkEqTrans (← mkAppM ``BitVec.or_comm #[a, b]) h)

theorem or_right {w : Nat} {x y z t : BitVec w} (h : y ||| z = t) : x ||| y ||| z = x ||| t := by rw [BitVec.or_assoc, h]
theorem or_mid {w : Nat} {x y z t : BitVec w} (h : x ||| z = t) : x ||| y ||| z = t ||| y := by
  rw [BitVec.or_assoc, BitVec.or_comm y z, ← BitVec.or_assoc, h]
theorem or_left' {w : Nat} {x y z t : BitVec w} (h : x ||| y = t) : x ||| (y ||| z) = t ||| z := by rw [← BitVec.or_assoc, h]
theorem or_mid' {w : Nat} {x y z t : BitVec w} (h : x ||| z = t) : x ||| (y ||| z) = t ||| y := by
  rw [BitVec.or_comm y z, ← BitVec.or_assoc, h]

/-- Neighbouring fields of a word that are put together. -/
simproc_decl joinOr ((_ ||| _ : BitVec _)) := fun e => do
  let_expr HOr.hOr _ _ _ _ a b := e | return .continue
  let some n ← widthOf? e | return .continue
  let give (new h : Expr) : SimpM Simp.Step := do return .visit { expr := new, proof? := some h }
  if let some (new, h) ← joinAny n a b then return ← give new h
  if let (``HOr.hOr, #[_, _, _, _, x, y]) := a.getAppFnArgs then
    if let some (t, h) ← joinAny n y b then return ← give (← mkAppM ``HOr.hOr #[x, t]) (← mkAppOptM ``or_right #[none, x, none, none, none, h])
    if let some (t, h) ← joinAny n x b then return ← give (← mkAppM ``HOr.hOr #[t, y]) (← mkAppOptM ``or_mid #[none, none, y, none, none, h])
  if let (``HOr.hOr, #[_, _, _, _, y, z]) := b.getAppFnArgs then
    if let some (t, h) ← joinAny n a y then return ← give (← mkAppM ``HOr.hOr #[t, z]) (← mkAppOptM ``or_left' #[none, none, none, z, none, h])
    if let some (t, h) ← joinAny n a z then return ← give (← mkAppM ``HOr.hOr #[t, y]) (← mkAppOptM ``or_mid' #[none, none, y, none, none, h])
  return .continue

/-- The same for a sum of two. -/
simproc_decl joinAdd ((_ + _ : BitVec _)) := fun e => do
  let_expr HAdd.hAdd _ _ _ _ a b := e | return .continue
  let some n ← widthOf? e | return .continue
  let two (a b : Expr) : MetaM (Option (Expr × Expr)) := do
    let some (m, x, i) := field? a | return none
    let some (k, y, j) := field? b | return none
    unless i == 0 && j == m && m > 0 && k + j ≤ n do return none
    let app := bvSet n (k + m) (bvAppend k m y x)
    return some (app, mkExpectedPropHint (mkAppN (mkConst ``join_add) #[mkNatLit n, mkNatLit m, mkNatLit k, x, y]) (← mkEq (← mkAppM ``HAdd.hAdd #[a, b]) app))
  if let some (new, h) ← two a b then return .visit { expr := new, proof? := some h }
  if let some (new, h) ← two b a then return .visit { expr := new, proof? := some (← mkEqTrans (← mkAppM ``BitVec.add_comm #[a, b]) h) }
  return .continue

/-- Neighbouring parts of one word, put together again. -/
simproc_decl joinExt (_ ++ _) := fun e => do
  let some (k, m, y, x) := appParts? e | return .continue
  let part (e : Expr) : Option (Nat × Expr × Nat) :=
    match e.getAppFnArgs with
    | (``BitVec.extractLsb', #[w, s, _, v]) => do return (← w.nat?, v, ← s.nat?)
    | (``BitVec.setWidth, #[w, _, v]) => do return (← w.nat?, v, 0)
    | _ => none
  let some (w, v, s) := part x | return .continue
  let some (w', v', s') := part y | return .continue
  unless w == w' && s' == s + m && k + s' ≤ w && v == v' && y.isAppOf ``BitVec.extractLsb' do return .continue
  let (new, h) := if x.isAppOf ``BitVec.setWidth then
      (bvSet (k + m) w v, mkAppN (mkConst ``ext_join0) #[mkNatLit w, mkNatLit m, mkNatLit k, v])
    else (mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit w) (mkNatLit s) (mkNatLit (k + m)) v,
      mkAppN (mkConst ``ext_join) #[mkNatLit w, mkNatLit s, mkNatLit m, mkNatLit k, v])
  return .visit { expr := new, proof? := some (mkExpectedPropHint h (← mkEq e new)) }

/-- A mask of the low bits, and a mask that keeps everything or nothing of a narrower value. -/
simproc_decl lowMask ((_ &&& _ : BitVec _)) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ x b := e | return .continue
  let some ⟨w, v⟩ ← getBitVecValue? b | return .continue
  if (← getBitVecValue? x).isSome then return .continue
  let v := v.toNat
  if let (``BitVec.setWidth, #[k, _, y]) := x.getAppFnArgs then
    if let some k := k.nat? then
      if k < w then
        let r := v % 2 ^ k
        if r == 2 ^ k - 1 || r == 0 then
          let all := mkApp (mkConst ``BitVec.allOnes) (mkNatLit k)
          let to := if r == 0 then litW k 0 else all
          let hm ← mkExpectedTypeHint (← mkEqRefl to) (← mkEq (bvSet k w b) to)
          let (n, new) := if r == 0 then (``mask_none, litW w 0) else (``mask_all, x)
          return .visit { expr := new, proof? := some (mkExpectedPropHint (mkAppN (mkConst n) #[mkNatLit k, mkNatLit w, y, b, hm, ← leDec k w]) (← mkEq e new)) }
  if v + 1 == 2 ^ (v + 1).log2 && v + 1 < 2 ^ w && v > 0 then
    let k := (v + 1).log2
    let new := bvSet w k (bvSet k w x)
    return .visit { expr := new, proof? := some (mkExpectedPropHint (mkAppN (mkConst ``and_mask) #[mkNatLit w, mkNatLit k, x, ← leDec k w]) (← mkEq e new)) }
  return .continue

/-- A literal factor goes first. The kernel unfolds a product by its second factor, which must not be a large number. -/
simproc_decl litFirst ((_ * _ : BitVec _)) := fun e => do
  let_expr HMul.hMul _ _ _ _ a b := e | return .continue
  if (← getBitVecValue? b).isSome && (← getBitVecValue? a).isNone then
    let h ← mkAppM ``BitVec.mul_comm #[a, b]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := some h }
  return .continue
simproc_decl litFirstNat ((_ * _ : Nat)) := fun e => do
  let_expr HMul.hMul _ _ _ _ a b := e | return .continue
  let la := (← getNatValue? a).isSome; let lb := (← getNatValue? b).isSome
  if (lb && !la) || (!la && !lb && Expr.lt b a) then
    let h ← mkAppM ``Nat.mul_comm #[a, b]
    let some (_, _, r) := (← inferType h).eq? | return .continue
    return .visit { expr := r, proof? := some h }
  return .continue

/-- Sign bit of a literal. -/
simproc_decl msbLit (BitVec.msb _) := fun e => do
  let_expr BitVec.msb w x := e | return .continue
  let some n := w.nat? | return .continue
  let some ⟨_, v⟩ ← getBitVecValue? x | return .continue
  let r : Bool := v.toNat ≥ 2 ^ (n - 1) && n > 0
  return .done { expr := toExpr r, proof? := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (toExpr r) }

theorem and_lits {w : Nat} (x a b c : BitVec w) (h : a &&& b = c) : x &&& a &&& b = x &&& c := by rw [BitVec.and_assoc, h]
/-- Two masks are one. -/
simproc_decl andMasks (_ &&& _ &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ xa b := e | return .continue
  let_expr HAnd.hAnd _ _ _ _ x a := xa | return .continue
  unless (← inferType x).isAppOf ``BitVec || (← whnfR (← inferType x)).isAppOf ``BitVec do return .continue
  let some ⟨w, v⟩ ← getBitVecValue? b | return .continue
  let some ⟨_, u⟩ ← getBitVecValue? a | return .continue
  let c := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit (u.toNat &&& v.toNat))
  let h ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq (← mkAppM ``HAnd.hAnd #[a, b]) c)
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[x, c], proof? := some (← mkAppM ``and_lits #[x, a, b, c, h]) }

theorem or_mask {w : Nat} (x a b : BitVec w) (h : a &&& b = 0#w) : (x ||| a) &&& b = x &&& b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_zero] at h ⊢
  generalize x.getLsbD i = p at *; generalize a.getLsbD i = q at *; generalize b.getLsbD i = r at *
  revert h; cases p <;> cases q <;> cases r <;> decide
/-- Bits set outside a mask. -/
simproc_decl orMask ((_ ||| _) &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ xa b := e | return .continue
  let_expr HOr.hOr _ _ _ _ x a := xa | return .continue
  unless (← whnfR (← inferType x)).isAppOf ``BitVec do return .continue
  let some ⟨w, v⟩ ← getBitVecValue? b | return .continue
  let some ⟨_, u⟩ ← getBitVecValue? a | return .continue
  unless u.toNat &&& v.toNat == 0 do return .continue
  let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit 0)
  let h ← mkExpectedTypeHint (← mkEqRefl z) (← mkEq (← mkAppM ``HAnd.hAnd #[a, b]) z)
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[x, b], proof? := some (← mkAppM ``or_mask #[x, a, b, h]) }

/-- A mask on the left goes to the right. -/
simproc_decl maskRight (_ &&& _) := fun e => do
  let_expr HAnd.hAnd _ _ _ _ a x := e | return .continue
  unless (← whnfR (← inferType x)).isAppOf ``BitVec do return .continue
  if (← getBitVecValue? a).isNone || (← getBitVecValue? x).isSome then return .continue
  return .visit { expr := ← mkAppM ``HAnd.hAnd #[x, a], proof? := some (← mkAppM ``BitVec.and_comm #[a, x]) }

/-- `x &&& mask` as a number, for a mask that is one run of ones. -/
simproc_decl maskNat (BitVec.toNat (_ &&& _)) := fun e => do
  let_expr BitVec.toNat wE a := e | return .continue
  let some w := wE.nat? | return .continue
  let lit? (x : Expr) : MetaM (Option Nat) := return (← getBitVecValue? x).map (·.2.toNat)
  let_expr HAnd.hAnd _ _ _ _ x y := a | return .continue
  let (x, y, flip) := if (← lit? x).isSome then (y, x, true) else (x, y, false)
  let some n ← lit? y | return .continue
  if n == 0 then return .continue
  let mut b := 0
  while n >>> b % 2 == 0 && b < w do b := b + 1
  let m := n >>> b
  let a' := (m + 1).log2
  if 2 ^ a' != m + 1 then return .continue
  let h ← mkDecideProof (← mkAppM ``LE.le #[mkNatLit (a' + b), wE])
  let pf ← mkAppM ``toNat_field #[x, mkNatLit a', mkNatLit b, h]
  let nat ← mkAppM ``BitVec.toNat #[x]
  let q ← if b == 0 then pure nat else mkAppM ``HDiv.hDiv #[nat, mkNatLit (2 ^ b)]
  let q ← mkAppM ``HMod.hMod #[q, mkNatLit (2 ^ a')]
  let q ← if b == 0 then pure q else mkAppM ``HMul.hMul #[q, mkNatLit (2 ^ b)]
  let pf ← if flip then mkEqTrans (← mkCongrArg (mkApp (mkConst ``BitVec.toNat) wE) (← mkAppM ``BitVec.and_comm #[y, x])) pf else pure pf
  if b == 0 then
    -- n / 2^0 % k * 2^0
    let pf2 ← mkAppM ``field0 #[nat, mkNatLit (2 ^ a')]
    let some (_, l, _) := (← inferType pf2).eq? | throwError "maskNat"
    return .visit { expr := q, proof? := some (← mkEqTrans (← mkExpectedTypeHint pf (← mkEq e l)) pf2) }
  return .visit { expr := q, proof? := some (← mkExpectedTypeHint pf (← mkEq e q)) }

theorem app_div {k m : Nat} (y : BitVec k) (x : BitVec m) : (y ++ x).toNat / 2 ^ m = y.toNat := by
  rw [toNat_app, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt x.isLt, Nat.zero_add]
theorem app_mod {k m : Nat} (y : BitVec k) (x : BitVec m) : (y ++ x).toNat % 2 ^ m = x.toNat := by
  rw [toNat_app, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
theorem app_mod_low {k m j : Nat} (y : BitVec k) (x : BitVec m) (h : j ≤ m) : (y ++ x).toNat % 2 ^ j = x.toNat % 2 ^ j := by
  rw [← app_mod y x, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)]
theorem app_shr {k m : Nat} (y : BitVec k) (x : BitVec m) : (y ++ x).toNat >>> m = y.toNat := by
  rw [Nat.shiftRight_eq_div_pow, app_div]
/-- The parts of a number that is two words. -/
def appPart (n : Name) (e a b : Expr) (pow : Bool) : SimpM Simp.Step := do
  let_expr BitVec.toNat _ v := a | return .continue
  let some (k, m, y, x) := appParts? v | return .continue
  let some c := b.nat? | return .continue
  unless c == (if pow then 2 ^ m else m) do return .continue
  let new := if n == ``app_mod then mkApp2 (mkConst ``BitVec.toNat) (mkNatLit m) x else mkApp2 (mkConst ``BitVec.toNat) (mkNatLit k) y
  return .visit { expr := new, proof? := some (← mkExpectedTypeHint (mkApp4 (mkConst n) (mkNatLit k) (mkNatLit m) y x) (← mkEq e new)) }
simproc_decl appDiv ((_ / _ : Nat)) := fun e => do
  let_expr HDiv.hDiv _ _ _ _ a b := e | return .continue
  appPart ``app_div e a b true
simproc_decl appMod ((_ % _ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ _ a b := e | return .continue
  if let (``BitVec.toNat, #[_, v]) := a.getAppFnArgs then
    if let (some (k, m, y, x), some c) := (appParts? v, b.nat?) then
      let j := c.log2
      if 0 < c && c == 2 ^ j && j < m then
        let new ← mkAppM ``HMod.hMod #[mkApp2 (mkConst ``BitVec.toNat) (mkNatLit m) x, b]
        let h := mkApp6 (mkConst ``app_mod_low) (mkNatLit k) (mkNatLit m) (mkNatLit j) y x (← leDec j m)
        return .visit { expr := new, proof? := some (mkExpectedPropHint h (← mkEq e new)) }
  appPart ``app_mod e a b true
simproc_decl appShr ((_ >>> _ : Nat)) := fun e => do
  let_expr HShiftRight.hShiftRight _ _ _ _ a b := e | return .continue
  appPart ``app_shr e a b false

/-! Quotient and remainder -/
section
variable {w : Nat} (x y : BitVec w)
@[a64_val] theorem sub_udiv_mul : x - x / y * y = x % y := by
  apply BitVec.eq_of_toNat_eq
  have h := Nat.div_add_mod x.toNat y.toNat
  have hx := x.isLt
  have hm : x.toNat / y.toNat * y.toNat ≤ x.toNat := Nat.div_mul_le_self ..
  rw [Nat.mul_comm] at h
  rw [sub_toNat, BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod]
  rw [Nat.mod_eq_of_lt (a := x.toNat / y.toNat * y.toNat) (by omega), ite_eq_left hm]
  omega
@[a64_val] theorem sub_sdiv_mul : x - x.sdiv y * y = x.srem y := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv, BitVec.toInt_srem]
  simp only [Int.bmod_mul_bmod, Int.sub_bmod_bmod]
  rw [show x.toInt - x.toInt.tdiv y.toInt * y.toInt = x.toInt.tmod y.toInt by have := Int.mul_tdiv_add_tmod x.toInt y.toInt; rw [Int.mul_comm] at this; omega, ← BitVec.toInt_srem]
  exact BitVec.toInt_bmod_cancel ..
/-- The order that a compiler gives to the factors. -/
@[a64_val] theorem sub_mul_udiv : x - y * (x / y) = x % y := by rw [BitVec.mul_comm]; exact sub_udiv_mul x y
@[a64_val] theorem sub_mul_sdiv : x - y * x.sdiv y = x.srem y := by rw [BitVec.mul_comm]; exact sub_sdiv_mul x y
theorem sdiv_fact (h : 0 < y.toInt) :
    (0 ≤ (x.srem y).toInt ∧ (x.srem y).toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt) ∨
    ((x.srem y).toInt < 0 ∧ (x.srem y).toInt + y.toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt + 1) := by
  have hne : y ≠ -1#w := by
    intro e; subst e; rw [BitVec.neg_one_eq_allOnes] at h
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0; simp at h
    · rw [BitVec.toInt_allOnes] at h; simp [h0] at h
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (.inr hne), BitVec.toInt_srem]
  have h1 := Int.mul_tdiv_add_tmod x.toInt y.toInt
  have h2 := Int.tmod_lt_of_pos x.toInt h
  have h3 := Int.lt_tmod_of_pos x.toInt h
  generalize x.toInt.tdiv y.toInt = q at *
  generalize x.toInt.tmod y.toInt = r at *
  rw [← h1]
  by_cases hr : 0 ≤ r
  · left
    rw [Int.add_comm, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega), Int.emod_eq_of_lt hr h2, Int.ediv_eq_zero_of_lt hr h2]
    omega
  · right
    have e : y.toInt * q + r = (r + y.toInt) + y.toInt * (q - 1) := by rw [Int.mul_sub]; omega
    rw [e, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ (by omega), Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
theorem word_cancel : x - (x - y) = y := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]
/-- As `sdiv_fact`, with a bound: a remainder that isn't 0 needs a divisor of at least 2. -/
theorem sdiv_fact' (h : 0 < y.toInt) :
    (0 ≤ (x.srem y).toInt ∧ (x.srem y).toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt) ∨
    ((x.srem y).toInt < 0 ∧ (x.srem y).toInt + y.toInt = x.toInt % y.toInt ∧ (x.sdiv y).toInt = x.toInt / y.toInt + 1 ∧ -(2 ^ (w - 2) : Nat) ≤ x.toInt / y.toInt) := by
  rcases sdiv_fact x y h with h1 | ⟨h1, h2, h3⟩
  · exact .inl h1
  · refine .inr ⟨h1, h2, h3, ?_⟩
    have h4 := Int.emod_nonneg x.toInt (show y.toInt ≠ 0 by omega)
    have h5 := Int.lt_tmod_of_pos x.toInt h
    rw [← BitVec.toInt_srem] at h5
    have hw : 2 ≤ w := by
      rcases w with _ | _ | w
      · simp [BitVec.eq_nil y] at h
      · have := BitVec.toInt_lt (x := y); simp at this; omega
      · omega
    have hx := BitVec.le_toInt x
    have e : (2 : Int) ^ (w - 1) = 2 * ((2 ^ (w - 2) : Nat) : Int) := by
      rw [show w - 1 = (w - 2) + 1 by omega, Int.pow_succ, Int.mul_comm]; simp
    rw [e] at hx
    generalize ((2 ^ (w - 2) : Nat) : Int) = P at *
    refine (Int.le_ediv_iff_mul_le h).2 ?_
    have hP : 0 ≤ P ∨ P < 0 := by omega
    have : -P * y.toInt ≤ -P * 2 := by
      have hP0 : 0 ≤ P := by
        rcases hP with h | h
        · exact h
        · exfalso; have := BitVec.toInt_lt (x := x); rw [e] at this; omega
      exact Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
    omega
theorem sdiv_mul_eq : (x.sdiv y * y).toNat = (x - x.srem y).toNat := by
  rw [← sub_sdiv_mul, word_cancel]
theorem udiv_mul_eq : (x / y * y).toNat = (x - x % y).toNat := by
  rw [← sub_udiv_mul, word_cancel]
end
@[a64_val] theorem clz5 (x : Half) : x.clz >>> 5 = if x = 0#32 then 1#32 else 0#32 := by
  by_cases h : x = 0#32
  · subst h; rw [ite_eq_left rfl]; decide
  · rw [ite_eq_right h]
    have h1 := (BitVec.clz_lt_iff_ne_zero (x := x)).2 h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h2 : x.clz.toNat < 32 := by have := BitVec.lt_def.1 h1; simpa using this
    simp; omega
@[a64_val] theorem clz6 (x : Word) : x.clz >>> 6 = if x = 0#64 then 1#64 else 0#64 := by
  by_cases h : x = 0#64
  · subst h; rw [ite_eq_left rfl]; decide
  · rw [ite_eq_right h]
    have h1 := (BitVec.clz_lt_iff_ne_zero (x := x)).2 h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have h2 : x.clz.toNat < 64 := by have := BitVec.lt_def.1 h1; simpa using this
    simp; omega
/-! Division by a constant as a product: `d * m = 2 ^ s + e` with a small `e`. -/
theorem magic_nat {x m s d e n : Nat} (hx : x < 2 ^ n) (hd : 0 < d) (h : d * m = 2 ^ s + e) (he : e * 2 ^ n ≤ 2 ^ s) : x * m / 2 ^ s = x / d := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  generalize x / d = q at *; generalize x % d = r at *
  -- d * (x * m) = x * 2 ^ s + x * e
  have h3 : d * (x * m) = x * 2 ^ s + x * e := by rw [Nat.mul_left_comm, h, Nat.mul_add]
  have h4 : x * e < 2 ^ s ∨ e = 0 := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exact .inr h
    · left; calc x * e < 2 ^ n * e := Nat.mul_lt_mul_of_pos_right hx h
        _ ≤ 2 ^ s := by rw [Nat.mul_comm]; exact he
  have h5 : x * 2 ^ s + 2 ^ s ≤ d * ((q + 1) * 2 ^ s) := by
    have : x + 1 ≤ d * (q + 1) := by rw [Nat.mul_add]; omega
    calc x * 2 ^ s + 2 ^ s = (x + 1) * 2 ^ s := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ d * (q + 1) * 2 ^ s := Nat.mul_le_mul_right _ this
      _ = d * ((q + 1) * 2 ^ s) := Nat.mul_assoc ..
  apply Nat.div_eq_of_lt_le
  · refine Nat.le_of_mul_le_mul_left ?_ hd
    rw [h3, ← Nat.mul_assoc]
    have : d * q * 2 ^ s ≤ x * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
    rcases h4 with h4 | h4
    · omega
    · subst h4; rw [h3]; omega
theorem magic_word {n w : Nat} (x : BitVec n) (m s d e : Nat) (hd : 0 < d) (h : d * m = 2 ^ s + e) (he : e * 2 ^ n ≤ 2 ^ s) (hd2 : d < 2 ^ n)
    (hm : m * 2 ^ n ≤ 2 ^ w) : (BitVec.ofNat w m * x.setWidth w).toNat / 2 ^ s = (x / BitVec.ofNat n d).toNat := by
  have hnp := Nat.two_pow_pos n
  have hx := x.isLt
  have hm1 : m ≤ 2 ^ w := Nat.le_trans (Nat.le_mul_of_pos_right _ hnp) hm
  have h1 : m * x.toNat < 2 ^ w := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rw [Nat.zero_mul]; exact Nat.two_pow_pos w
    · exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx h0) hm
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_setWidth, ← Nat.mul_mod, Nat.mod_eq_of_lt h1, BitVec.toNat_udiv, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hd2, Nat.mul_comm, magic_nat hx hd h he]
theorem magic_shr {n w : Nat} (x : BitVec n) (m s d e : Nat) (hd : 0 < d) (h : d * m = 2 ^ s + e) (he : e * 2 ^ n ≤ 2 ^ s) (hd2 : d < 2 ^ n)
    (hm : m * 2 ^ n ≤ 2 ^ w) (hnw : n ≤ w) : (BitVec.ofNat w m * x.setWidth w) >>> s = (x / BitVec.ofNat n d).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, magic_word x m s d e hd h he hd2 hm, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by omega) hnw)
theorem magic_ext {n w : Nat} (x : BitVec n) (m s d e k : Nat) (hd : 0 < d) (h : d * m = 2 ^ s + e) (he : e * 2 ^ n ≤ 2 ^ s) (hd2 : d < 2 ^ n)
    (hm : m * 2 ^ n ≤ 2 ^ w) : (BitVec.ofNat w m * x.setWidth w).extractLsb' s k = (x / BitVec.ofNat n d).setWidth k := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, magic_word x m s d e hd h he hd2 hm, BitVec.toNat_setWidth]
theorem quot_width {n k v : Nat} (x : BitVec n) (d : Nat) (h : 2 ^ n ≤ d * 2 ^ k) (hd2 : d < 2 ^ n) :
    ((x / BitVec.ofNat n d).setWidth k).setWidth v = (x / BitVec.ofNat n d).setWidth v := by
  have hx := x.isLt
  have : (x / BitVec.ofNat n d).toNat < 2 ^ k := by
    rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd2]
    exact Nat.div_lt_of_lt_mul (by omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt this]
/-- `lit m * x.setWidth w` with a shift by `s` that is a division: `x`, its width, `m`, `d`. -/
def magic? (p : Expr) (s : Nat) : MetaM (Option (Expr × Nat × Nat × Nat × Nat)) := do
  let_expr HMul.hMul _ _ _ _ a b := p | return none
  let some m := wordLit? a | return none
  let_expr BitVec.setWidth _ _ x := b | return none
  let some n ← widthOf? x | return none
  let some w ← widthOf? p | return none
  if m < 2 || s > 200 || n > w then return none
  let d := (2 ^ s + m - 1) / m
  if d < 2 || d ≥ 2 ^ n then return none
  let e := d * m - 2 ^ s
  if e * 2 ^ n ≤ 2 ^ s && m * 2 ^ n ≤ 2 ^ w then return some (x, n, w, m, d) else return none
def magicArgs (x : Expr) (n w m s d : Nat) : MetaM (Array Expr) := do
  let dec (p : Expr) : MetaM Expr := mkDecideProof p
  let pw (k : Nat) := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let mul (a b : Expr) := mkAppM ``HMul.hMul #[a, b]
  let e := d * m - 2 ^ s
  return #[mkNatLit n, mkNatLit w, x, mkNatLit m, mkNatLit s, mkNatLit d, mkNatLit e, ← dec (← mkAppM ``LT.lt #[mkNatLit 0, mkNatLit d]),
    ← dec (← mkEq (← mul (mkNatLit d) (mkNatLit m)) (← mkAppM ``HAdd.hAdd #[← pw s, mkNatLit e])),
    ← dec (← mkAppM ``LE.le #[← mul (mkNatLit e) (← pw n), ← pw s]), ← dec (← mkAppM ``LT.lt #[mkNatLit d, ← pw n]),
    ← dec (← mkAppM ``LE.le #[← mul (mkNatLit m) (← pw n), ← pw w])]
simproc_decl magicShr ((_ : BitVec _) >>> (_ : Nat)) := fun e => do
  let_expr HShiftRight.hShiftRight _ _ _ _ p s := e | return .continue
  let some s := s.nat? | return .continue
  let some (x, n, w, m, d) ← magic? p s | return .continue
  let h := mkAppN (mkConst ``magic_shr) ((← magicArgs x n w m s d).push (← leDec n w))
  let new := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit n) (mkNatLit w) (← mkAppM ``HDiv.hDiv #[x, litW n d])
  return .visit { expr := new, proof? := mkExpectedPropHint h (← mkEq e new) }
simproc_decl magicExt (BitVec.extractLsb' _ _ _) := fun e => do
  let_expr BitVec.extractLsb' _ s k p := e | return .continue
  let some s := s.nat? | return .continue
  let some k := k.nat? | return .continue
  let some (x, n, w, m, d) ← magic? p s | return .continue
  let a ← magicArgs x n w m s d
  let h := mkAppN (mkConst ``magic_ext) (a[0:7].toArray ++ #[mkNatLit k] ++ a[7:].toArray)
  let new := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit n) (mkNatLit k) (← mkAppM ``HDiv.hDiv #[x, litW n d])
  return .visit { expr := new, proof? := mkExpectedPropHint h (← mkEq e new) }
simproc_decl quotWidth (BitVec.setWidth _ (BitVec.setWidth _ (_ / _))) := fun e => do
  let_expr BitVec.setWidth _ v i := e | return .continue
  let_expr BitVec.setWidth _ k q := i | return .continue
  let_expr HDiv.hDiv _ _ _ _ x d := q | return .continue
  let some n ← widthOf? x | return .continue
  let some d := wordLit? d | return .continue
  let some k := k.nat? | return .continue
  if k ≥ n || 2 ^ n > d * 2 ^ k then return .continue
  let pw (k : Nat) := mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
  let h := mkAppN (mkConst ``quot_width) #[mkNatLit n, mkNatLit k, v, x, mkNatLit d,
    ← mkDecideProof (← mkAppM ``LE.le #[← pw n, ← mkAppM ``HMul.hMul #[mkNatLit d, ← pw k]]), ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit d, ← pw n])]
  let new := mkApp3 (mkConst ``BitVec.setWidth) (mkNatLit n) v q
  return .visit { expr := new, proof? := mkExpectedPropHint h (← mkEq e new) }

/-! Conditions as numbers -/
section
variable {w : Nat} {p q : Prop} [Decidable p] [Decidable q]
theorem bit_and_bit : ((if p then 1#w else 0#w) &&& (if q then 1#w else 0#w)) = if p ∧ q then 1#w else 0#w := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem bit_or_bit : ((if p then 1#w else 0#w) ||| (if q then 1#w else 0#w)) = if p ∨ q then 1#w else 0#w := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
@[a64_val] theorem bits_and1 : ((if p then 1#w else 0#w) &&& (if q then 1#w else 0#w)) = if p ∧ q then 1#w else 0#w := bit_and_bit
@[a64_val] theorem bits_and2 : ((if p then 0#w else 1#w) &&& (if q then 1#w else 0#w)) = if ¬ p ∧ q then 1#w else 0#w := by
  rw [← bit_and_bit]; by_cases hp : p <;> simp [hp]
@[a64_val] theorem bits_and3 : ((if p then 1#w else 0#w) &&& (if q then 0#w else 1#w)) = if p ∧ ¬ q then 1#w else 0#w := by
  rw [← bit_and_bit]; by_cases hq : q <;> simp [hq]
@[a64_val] theorem bits_and4 : ((if p then 0#w else 1#w) &&& (if q then 0#w else 1#w)) = if ¬ p ∧ ¬ q then 1#w else 0#w := by
  rw [← bit_and_bit]; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
@[a64_val] theorem bits_or1 : ((if p then 1#w else 0#w) ||| (if q then 1#w else 0#w)) = if p ∨ q then 1#w else 0#w := bit_or_bit
@[a64_val] theorem bits_or2 : ((if p then 0#w else 1#w) ||| (if q then 1#w else 0#w)) = if ¬ p ∨ q then 1#w else 0#w := by
  rw [← bit_or_bit]; by_cases hp : p <;> simp [hp]
@[a64_val] theorem bits_or3 : ((if p then 1#w else 0#w) ||| (if q then 0#w else 1#w)) = if p ∨ ¬ q then 1#w else 0#w := by
  rw [← bit_or_bit]; by_cases hq : q <;> simp [hq]
@[a64_val] theorem bits_or4 : ((if p then 0#w else 1#w) ||| (if q then 0#w else 1#w)) = if ¬ p ∨ ¬ q then 1#w else 0#w := by
  rw [← bit_or_bit]; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
end

theorem step_then {w : Nat} {c : Prop} [Decidable c] {t e k : BitVec w} (h : t = e + k) : (if c then t else e) = e + (if c then k else 0#w) := by
  subst h; by_cases hc : c <;> simp [hc]
theorem step_else {w : Nat} {c : Prop} [Decidable c] {t e k : BitVec w} (h : e = t + k) : (if c then t else e) = t + (if c then 0#w else k) := by
  subst h; by_cases hc : c <;> simp [hc]
/-- `if c then x + 1 else x` as a sum: a counter that a condition moves. -/
simproc_decl iteStep (ite _ _ _) := fun e => do
  let_expr ite ty c inst t f := e | return .continue
  let some w := tyWidth? ty | return .continue
  if (wordLit? t).isSome || (wordLit? f).isSome || w < 16 then return .continue
  let ((l1, l2), s) := (do let x ← parseLin t; let y ← parseLin f; return (x, y) : StateM LinSt (Expr × Expr)).run {}
  let p := polyOf l1 s.atoms.size w; let q := polyOf l2 s.atoms.size w
  let m := 2 ^ w
  if p[0]! == q[0]! || p.extract 1 p.size != q.extract 1 q.size then return .continue
  let k := (p[0]! + m - q[0]!) % m
  let (n, a, b, k) := if k < m - k then (``step_then, f, t, k) else (``step_else, t, f, m - k)
  let kE := litW w k
  let some h ← linEq? b (bAdd w a kE) w | return .continue
  let r ← mkAppOptM n #[none, some c, some inst, some t, some f, some kE, some h]
  let some (_, _, new) := (← inferType r).eq? | return .continue
  return .visit { expr := new, proof? := mkExpectedPropHint r (← mkEq e new) }

/-! A bitwise or is 0 when all parts are. -/
section
variable {w s n : Nat} (x y : BitVec w)
theorem or_zero : (x ||| y = 0#w) = (x = 0#w ∧ y = 0#w) := by simp
theorem or_zero' : (0#w = x ||| y) = (x = 0#w ∧ y = 0#w) := (propext eq_comm).trans (or_zero x y)
theorem ext_or_zero : ((x ||| y).extractLsb' s n = 0#n) = (x.extractLsb' s n = 0#n ∧ y.extractLsb' s n = 0#n) := by
  rw [show (x ||| y).extractLsb' s n = x.extractLsb' s n ||| y.extractLsb' s n by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi], or_zero]
theorem ext_or_zero' : (0#n = (x ||| y).extractLsb' s n) = (x.extractLsb' s n = 0#n ∧ y.extractLsb' s n = 0#n) := (propext eq_comm).trans (ext_or_zero x y)
theorem bit_one (z : BitVec 1) : (z = 1#1) = ¬ z = 0#1 := by
  rcases BitVec.eq_zero_or_eq_one z with h | h <;> subst h <;> simp
theorem ext_or_one : ((x ||| y).extractLsb' s 1 = 1#1) = ¬ (x.extractLsb' s 1 = 0#1 ∧ y.extractLsb' s 1 = 0#1) := by rw [bit_one, ext_or_zero]
theorem ext_or_one' : (1#1 = (x ||| y).extractLsb' s 1) = ¬ (x.extractLsb' s 1 = 0#1 ∧ y.extractLsb' s 1 = 0#1) := (propext eq_comm).trans (ext_or_one x y)
end

/-- The sign as a mask. -/
theorem sign_mask {n : Nat} (x : BitVec (n + 1)) : x.sshiftRight n = if x.toInt < 0 then BitVec.allOnes (n + 1) else 0#(n + 1) := by
  have hm : (x.toInt < 0) = (x.msb = true) := by rw [BitVec.msb_eq_toInt]; simp
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  simp only [show ¬ n + 1 ≤ i by omega, decide_false, Bool.not_false, Bool.true_and]
  have hg : (if n + i < n + 1 then x.getLsbD (n + i) else x.msb) = x.msb := by
    split
    · next h => rw [show n + i = n by omega, BitVec.msb_eq_getLsbD_last]; rfl
    · rfl
  rw [hg]
  by_cases h : x.msb = true
  · rw [ite_eq_left (hm ▸ h), h, BitVec.getLsbD_allOnes]; simp [hi]
  · rw [ite_eq_right (hm ▸ h)]; simp [h]
@[a64_val] theorem and_sign32 (x y : Half) : y &&& x.sshiftRight 31 = if x.toInt < 0 then y else 0#32 := by
  rw [show x.sshiftRight 31 = _ from sign_mask (n := 31) x]; split
  · exact BitVec.and_allOnes
  · exact BitVec.and_zero
@[a64_val] theorem sign_and32 (x y : Half) : x.sshiftRight 31 &&& y = if x.toInt < 0 then y else 0#32 := by rw [BitVec.and_comm]; exact and_sign32 x y
@[a64_val] theorem and_sign64 (x y : Word) : y &&& x.sshiftRight 63 = if x.toInt < 0 then y else 0#64 := by
  rw [show x.sshiftRight 63 = _ from sign_mask (n := 63) x]; split
  · exact BitVec.and_allOnes
  · exact BitVec.and_zero
@[a64_val] theorem sign_and64 (x y : Word) : x.sshiftRight 63 &&& y = if x.toInt < 0 then y else 0#64 := by rw [BitVec.and_comm]; exact and_sign64 x y
/-- Leading zeros against a power of two. -/
theorem clz_cases {w : Nat} (x : BitVec w) (k : Nat) (hk : k ≤ w) :
    (x.toNat < 2 ^ (w - k) ∧ k ≤ x.clz.toNat) ∨ (2 ^ (w - k) ≤ x.toNat ∧ x.clz.toNat < k) := by
  have hw : w % 2 ^ w = w := Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have h1 : x.clz.toNat ≤ w := by have := BitVec.clz_le (x := x); simpa [BitVec.le_def, hw] using this
  by_cases h0 : x = 0#w
  · subst h0; left; refine ⟨by simp [Nat.two_pow_pos], ?_⟩
    have : (BitVec.clz 0#w).toNat = w := by simp [BitVec.clz_eq_iff_eq_zero.2, hw]
    omega
  · have hlt : x.toNat < 2 ^ (w - x.clz.toNat) := by simpa using BitVec.toNat_lt_two_pow_sub_clz (x := x)
    have hge : 2 ^ (w - x.clz.toNat - 1) ≤ x.toNat := by
      have : 0 < w := by rcases Nat.eq_zero_or_pos w with h | h; · subst h; exact absurd (BitVec.eq_nil x) h0
                         · exact h
      simpa [Nat.sub_right_comm] using BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (x := x) this h0
    by_cases h : k ≤ x.clz.toNat
    · exact .inl ⟨Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), h⟩
    · exact .inr ⟨Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hge, by omega⟩
/-- Leading zeros of a number of `w` bits that is below `2 ^ k`. -/
def clzN (w x : Nat) : Nat → Nat
  | 0 => w
  | k + 1 => if 2 ^ k ≤ x then w - (k + 1) else clzN w x k
theorem clz_below {w : Nat} (x : BitVec w) : ∀ k, k ≤ w → x.toNat < 2 ^ k → x.clz.toNat = clzN w x.toNat k
  | 0, _, h => by
    rcases clz_cases x w (Nat.le_refl _) with ⟨_, h1⟩ | ⟨h1, _⟩
    · have hw : w % 2 ^ w = w := Nat.mod_eq_of_lt Nat.lt_two_pow_self
      have h2 : x.clz.toNat ≤ w := by have := BitVec.clz_le (x := x); simpa [BitVec.le_def, hw] using this
      exact Nat.le_antisymm h2 h1
    · rw [Nat.sub_self] at h1; omega
  | k + 1, hk, h => by
    unfold clzN; split
    · next h3 =>
      apply Nat.le_antisymm
      · rcases clz_cases x (w - k) (Nat.sub_le ..) with ⟨h1, _⟩ | ⟨_, h1⟩
        · rw [show w - (w - k) = k by omega] at h1; omega
        · omega
      · rcases clz_cases x (w - (k + 1)) (Nat.sub_le ..) with ⟨_, h1⟩ | ⟨h1, _⟩
        · exact h1
        · rw [show w - (w - (k + 1)) = k + 1 by omega] at h1; omega
    · next h3 => exact clz_below x k (by omega) (by omega)
theorem tn_clz {w : Nat} (x : BitVec w) : x.clz.toNat = clzN w x.toNat w := clz_below x w (Nat.le_refl _) x.isLt
theorem pair_or (hi lo : Half) : hi.toNat <<< 32 ||| lo.toNat = hi.toNat * 4294967296 + lo.toNat := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt lo.isLt, Nat.shiftLeft_eq]
@[a64_val] theorem beq_word_false {w : Nat} (x y : BitVec w) : ((x == y) = false) = ¬ (x = y) := by simp
@[a64_val] theorem beq_word_true {w : Nat} (x y : BitVec w) : ((x == y) = true) = (x = y) := by simp
end Arm64.Prove
