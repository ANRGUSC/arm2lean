import Arm2Lean

open Arm2Lean

/- The high halves of X0/X1 can have unrelated contents. Equality here is on
   all 64 bits of the output register, including its cleared high half. -/
example (s : State) (hi₀ hi₁ a b : Word)
    (h₀ : s.x 0 = hi₀ ++ a) (h₁ : s.x 1 = hi₁ ++ b) :
    ∃ t, run umaxWords s = some t ∧
      t.x 0 = (max a b).zeroExtend 64 ∧ t.pc = s.x 30 ∧ Frame s t := by
  obtain ⟨t, hr, hx, hp, hf⟩ := umax_correct s
  refine ⟨t, hr, ?_, hp, hf⟩
  change t.x 0 = (max ((s.x 0).setWidth 32) ((s.x 1).setWidth 32)).zeroExtend 64 at hx
  rw [h₀, h₁] at hx
  simpa only [BitVec.setWidth_append_eq_right] using hx

-- Unsupported words never execute, even when followed by a valid RET.
example (s : State) : run [] s = none := rfl
example (s : State) : run [0xffffffff, 0xd65f03c0] s = none := rfl
example (s : State) : run [0x6b01001f, 0x1a818000] s = none := rfl
example (s : State) : run [0xd65f03c0, 0xd65f03c0] s = none := rfl
example : decode 0x1a818400 = none := rfl -- CSINC
example : decode 0x6b01041f = none := rfl -- CMP with shift
example : decode 0xd61f03c0 = none := rfl -- BR X30
example : decode 0x9a818000 = some (.csel true 0 0 1 8) := rfl
example : decode 0x1a812000 = some (.csel false 0 0 1 2) := rfl

-- Reject clobbers and alternate return targets for the static frame check.
example : leafBody umaxWords = true := rfl
example : leafBody umaxCSWords = true := rfl
example : leafBody rustMaxWords = true := rfl
example : leafBody [0x8b01001e, 0xd65f03c0] = false := rfl -- writes X30
example : leafBody [0xd65f0020] = false := rfl -- RET X1
example (s : State) : run [0xd65f0020] s = some { s with pc := s.x 1 } := rfl

-- Spot checks for carry, borrow, zero, sign and signed overflow.
example : arithFlags false 0xffffffff#32 1 0 = ⟨false, true, true, false⟩ := rfl
example : arithFlags false 0x7fffffff#32 1 0x80000000 = ⟨true, false, false, true⟩ := rfl
example : arithFlags true 0#64 1 0xffffffffffffffff = ⟨true, false, false, false⟩ := rfl
example : arithFlags true 0x8000000000000000#64 1 0x7fffffffffffffff =
    ⟨false, false, true, true⟩ := rfl

#print axioms umax_correct
#print axioms umaxCS_correct
#print axioms rustMax_correct
#print axioms add64_correct
#print axioms leafBody_correct

-- UBFM is accepted only with the LSR alias's imms and width constraints.
example : decode 0x531f7c00 = some (.lsr false 0 0 31) := rfl
example : decode 0xd37ffc00 = some (.lsr true 0 0 63) := rfl
example : decode 0x53207c00 = none := rfl -- out-of-range immr for W
example : decode 0x53047800 = none := rfl -- different imms
example : decode 0xd300fc00 = none := rfl -- wrong N for X
example : decode 0x8a210000 = some (.bic true 0 0 1) := rfl
example : decode 0x0a210400 = none := rfl -- shifted BIC
example : decode 0x0a010000 = none := rfl -- AND
example : leafBody pwmWords = true := rfl
example : leafBody differenceWords = true := rfl

#print axioms pwm_correct
#print axioms difference_correct
#print axioms frame_exec
