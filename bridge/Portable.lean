import Generated.CBigger
import Arm2Lean

open Arm2Lean

namespace Portable

/-- All three leaf routines compute the same unsigned result, with arbitrary
    incoming memory, flags and unused registers. RV2Lean initializes its own
    argument registers from the low halves of the two AArch64 inputs. -/
theorem bigger (a : Arm2Lean.State) (r : Machine.RiscV.State) (z : Nat) :
    ∃ c rust,
      run umaxWords a = some c ∧ run rustMaxWords a = some rust ∧
      Frame a c ∧ Frame a rust ∧ c.pc = a.x 30 ∧ rust.pc = a.x 30 ∧
      c.x 0 = rust.x 0 ∧
      (c.x 0).toNat = max (readW a 0).toNat (readW a 1).toNat ∧
      RV2Lean.Correct CBigger.image
        (RV2Lean.enter CBigger.image.entry (readW a 0).toNat (readW a 1).toNat z r)
        (c.x 0).toNat := by
  obtain ⟨c, hc, vc, pc, fc⟩ := umax_correct a
  obtain ⟨t, ht, vt, pt, ft⟩ := rustMax_correct a
  refine ⟨c, t, hc, ht, fc, ft, pc, pt, vc.trans vt.symm, ?_, ?_⟩
  · rw [vc]
    simp [BitVec.max_def, Nat.max_def, BitVec.le_def, apply_ite]
    split <;> omega
  · have h (x y : BitVec 32) :
        ((max x y).zeroExtend 64).toNat = CBigger.scalar x.toNat y.toNat z := by
      have hm (v : BitVec 32) : Machine.RiscV.mask v.toNat = v.toNat :=
        Nat.mod_eq_of_lt v.isLt
      simp only [CBigger.scalar, hm]
      simp [BitVec.max_def, BitVec.le_def, apply_ite]
      split <;> split <;> omega
    rw [vc, h]
    exact CBigger.scalar_correct _ _ _ _
#print axioms bigger
end Portable
