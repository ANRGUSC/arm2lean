import Std
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Port_pwm_us
variable (x y z : BitVec 32)
def contract (x y z : BitVec 32) : BitVec 32 := (x / 16#32)
-- 210704  53047c00 d65f03c0
def a64 (x y z : BitVec 32) : BitVec 32 := (let a0 := (x >>> 4); a0)
theorem a64_correct : a64 x y z = contract x y z := by
  unfold a64 contract
  bv_decide (config := { timeout := 90 })
#print axioms a64_correct
-- 11590  00455513 00008067
def rv32 (x y z : BitVec 32) : BitVec 32 := (let rv0 := x >>> 4; rv0)
theorem rv32_correct : rv32 x y z = contract x y z := by
  unfold rv32 contract
  bv_decide (config := { timeout := 90 })
#print axioms rv32_correct
theorem portable : a64 x y z = rv32 x y z :=
  (a64_correct x y z).trans (rv32_correct x y z).symm
#print axioms portable
end Port_pwm_us
