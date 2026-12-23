import Arm2Lean
import PwmRV
import DiffRV

open Arm2Lean
open Machine.RiscV (mask modulus unsigned)
namespace Portable

private theorem mask32 (v : BitVec 32) : mask v.toNat = v.toNat :=
  Nat.mod_eq_of_lt v.isLt

theorem pwm_value (x y : BitVec 32) (z : Nat) :
    ((x >>> 4).zeroExtend 64).toNat = PwmRV.scalar x.toNat y.toNat z := by
  simp only [PwmRV.scalar, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, mask, modulus]
  omega

theorem diff_value (x y : BitVec 32) (z : Nat) :
    ((x &&& ~~~y).zeroExtend 64).toNat = DiffRV.scalar x.toNat y.toNat z := by
  have inv : mask (y.toNat ^^^ unsigned (-1)) = (~~~y).toNat := by
    have eq : ~~~y = y ^^^ (0xffffffff : BitVec 32) := by
      exact BitVec.xor_allOnes.symm
    rw [eq, ← mask32 (y ^^^ 0xffffffff), BitVec.toNat_xor]
    rfl
  simp only [DiffRV.scalar, mask32, inv]
  rw [← BitVec.toNat_and, mask32, BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  omega

/-- For each incoming ARM state, start RV32 at its own entry with corresponding
    low 32-bit arguments. The shared observation is the unsigned result. -/
def Agrees (words : List Word) (image : RV2Lean.Image)
    (spec : Word → Word → Word) (a : Arm2Lean.State) (r : Machine.RiscV.State) (z : Nat) : Prop :=
  ∃ t, run words a = some t ∧ Frame a t ∧ t.pc = a.x 30 ∧
    t.x 0 = (spec (readW a 0) (readW a 1)).zeroExtend 64 ∧
    RV2Lean.Correct image
      (RV2Lean.enter image.entry (readW a 0).toNat (readW a 1).toNat z r) (t.x 0).toNat

theorem pwm_us (a r z) :
    Agrees pwmWords PwmRV.image (fun x _ => x / 16) a r z := by
  obtain ⟨t, ht, hv, hp, hf⟩ := pwm_correct a
  refine ⟨t, ht, hf, hp, ?_, ?_⟩
  · rw [hv]
    have h (x : Word) : x >>> 4 = x / 16 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv]
      rfl
    rw [h]
  · rw [hv, pwm_value _ (readW a 1) z]
    exact PwmRV.scalar_correct _ _ _ _

theorem difference (a r z) :
    Agrees differenceWords DiffRV.image (fun x y => x ^^^ (x &&& y)) a r z := by
  obtain ⟨t, ht, hv, hp, hf⟩ := difference_correct a
  refine ⟨t, ht, hf, hp, ?_, ?_⟩
  · rw [hv]
    have h (x y : Word) : x &&& ~~~y = x ^^^ (x &&& y) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi] <;> grind
    rw [h]
  · rw [hv, diff_value _ _ z]
    exact DiffRV.scalar_correct _ _ _ _

#print axioms pwm_us
#print axioms difference
end Portable
