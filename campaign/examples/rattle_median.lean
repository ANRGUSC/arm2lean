import Std
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Port_rattle_median
variable (x y z : BitVec 32)
def contract (x y z : BitVec 32) : BitVec 32 := (if (BitVec.ult (if (BitVec.ult x y) then x else y) (if (BitVec.ult (if (BitVec.ult x y) then y else x) z) then (if (BitVec.ult x y) then y else x) else z)) then (if (BitVec.ult (if (BitVec.ult x y) then y else x) z) then (if (BitVec.ult x y) then y else x) else z) else (if (BitVec.ult x y) then x else y))
-- 210138  6b01001f 540000e2 6b02003f 1a823028 6b02001f 1a803101 2a0103e0 d65f03c0 6b02001f 54000082 6b00003f 54ffff62 14000003 6b02003f 54ffff02 6b02001f 1a823000 d65f03c0
def a64 (x y z : BitVec 32) : BitVec 32 := (let a0 := y; let a1 := if (BitVec.ult x z) then x else z; let a2 := y; let a3 := if (BitVec.ult x z) then x else z; let a4 := if (BitVec.ult y z) then y else z; let a5 := if (BitVec.ult x z) then a4 else x; let a6 := a5; if (BitVec.ule y x) then if (BitVec.ule z x) then if (BitVec.ule z y) then a0 else a1 else if (BitVec.ule x y) then a2 else a3 else a6)
theorem a64_correct : a64 x y z = contract x y z := by
  unfold a64 contract
  bv_decide (config := { timeout := 60 })
#print axioms a64_correct
-- 110ec  00b57a63 00c5e463 00060593 00c56863 00008067 00c57863 00a5e863 00058513 00008067 fec5fce3 00c56463 00060513 00008067
def rv32 (x y z : BitVec 32) : BitVec 32 := (let rv0 := y + 0#32; let rv1 := z + 0#32; let rv2 := if BitVec.ult x z then x else rv1; let rv3 := if BitVec.ult y z then rv2 else rv0; let rv4 := if BitVec.ult y x then rv2 else rv0; let rv5 := if BitVec.ult x z then rv4 else rv3; let rv6 := if BitVec.ult x z then rv0 else x; let rv7 := rv1 + 0#32; let rv8 := if BitVec.ult x z then rv7 else x; let rv9 := if BitVec.ult y z then rv6 else rv8; let rv10 := if BitVec.ult x y then rv9 else rv5; rv10)
theorem rv32_correct : rv32 x y z = contract x y z := by
  unfold rv32 contract
  bv_decide (config := { timeout := 60 })
#print axioms rv32_correct
theorem portable : a64 x y z = rv32 x y z :=
  (a64_correct x y z).trans (rv32_correct x y z).symm
#print axioms portable
end Port_rattle_median
