import Arm2Lean.Exec

namespace Arm2Lean

/-- CMP W0, W1 / CSEL W0, W0, W1, HI / RET -/
def umaxWords : List Word := [0x6b01001f, 0x1a818000, 0xd65f03c0]

theorem umax_correct (s : State) :
    ∃ t, run umaxWords s = some t ∧
      t.x 0 = (max (readW s 0) (readW s 1)).zeroExtend 64 ∧
      t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · let a := readW s 0
    let b := readW s 1
    change (if (decide (b ≤ a) && !(a - b == 0)) then a else b).zeroExtend 64 =
      (max a b).zeroExtend 64
    rw [BitVec.max_def]
    bv_decide
  · intro i hi
    change (if i = 0 then _ else s.x i) = _
    exact ite_eq_right hi

end Arm2Lean
