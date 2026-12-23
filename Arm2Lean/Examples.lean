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
    simp
    split <;> split <;> grind
  · intro i hi
    change (if i = 0 then _ else s.x i) = _
    exact ite_eq_right hi

/-- CMP W0, W1 / CSEL W0, W0, W1, CS / RET. CS includes equality. -/
def umaxCSWords : List Word := [0x6b01001f, 0x1a812000, 0xd65f03c0]

theorem umaxCS_correct (s : State) :
    ∃ t, run umaxCSWords s = some t ∧
      t.x 0 = (max (readW s 0) (readW s 1)).zeroExtend 64 ∧
      t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · let a := readW s 0
    let b := readW s 1
    change (if decide (b ≤ a) then a else b).zeroExtend 64 = (max a b).zeroExtend 64
    rw [BitVec.max_def]
    simp
    split <;> split <;> grind
  · intro i hi
    change (if i = 0 then _ else s.x i) = _
    exact ite_eq_right hi

/-- CMP W1, W0 / CSEL W0, W1, W0, HI / RET. The compiler swapped operands. -/
def rustMaxWords : List Word := [0x6b00003f, 0x1a808020, 0xd65f03c0]

theorem rustMax_correct (s : State) :
    ∃ t, run rustMaxWords s = some t ∧
      t.x 0 = (max (readW s 0) (readW s 1)).zeroExtend 64 ∧
      t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · let a := readW s 0
    let b := readW s 1
    change (if (decide (a ≤ b) && !(b - a == 0)) then b else a).zeroExtend 64 =
      (max a b).zeroExtend 64
    rw [BitVec.max_def]
    simp
    split <;> split <;> grind
  · intro i hi
    change (if i = 0 then _ else s.x i) = _
    exact ite_eq_right hi

/-- ADD X0, X0, X1 / RET, with modular addition and no NZCV write. -/
theorem add64_correct (s : State) :
    ∃ t, run [0x8b010000, 0xd65f03c0] s = some t ∧
      t.x 0 = s.x 0 + s.x 1 ∧ t.flags = s.flags ∧ t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 0 then _ else s.x i) = _
  exact ite_eq_right hi

/-- LSR W0, W0, #4 / RET -/
def pwmWords : List Word := [0x53047c00, 0xd65f03c0]

theorem pwm_correct (s : State) :
    ∃ t, run pwmWords s = some t ∧
      t.x 0 = (readW s 0 >>> 4).zeroExtend 64 ∧
      t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 0 then _ else s.x i) = _
  exact ite_eq_right hi

/-- BIC W0, W0, W1 / RET -/
def differenceWords : List Word := [0x0a210000, 0xd65f03c0]

theorem difference_correct (s : State) :
    ∃ t, run differenceWords s = some t ∧
      t.x 0 = (readW s 0 &&& ~~~(readW s 1)).zeroExtend 64 ∧
      t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro i hi
  change (if i = 0 then _ else s.x i) = _
  exact ite_eq_right hi

end Arm2Lean
