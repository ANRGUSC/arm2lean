import Std
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Port_security
variable (x y z : BitVec 32)
def contract (x y z : BitVec 32) : BitVec 32 := ((5#32 - (4#32 * (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 1 y)))) + (if ((BitVec.zeroExtend 32 (BitVec.extractLsb' 0 2 x)) == 0#32) then 0#32 else (((BitVec.zeroExtend 32 (BitVec.extractLsb' 0 2 x)) * 4#32) - 3#32)))
-- 21094c  12000408 d503201f 10f7bf69 b8685928 7200003f 11001509 1a880520 d65f03c0
def a64 (x y z : BitVec 32) : BitVec 32 := (let a0 := (x &&& 3#32); let a1 := if a0 == 0#32 then 0#32 else if a0 == 1#32 then 1#32 else if a0 == 2#32 then 5#32 else 9#32; let a2 := (a1 + 5#32); let a3 := if ((y &&& 1#32) == 0#32) then a2 else (a1 + 1#32); a3)
theorem a64_correct : a64 x y z = contract x y z := by
  unfold a64 contract
  bv_decide (config := { timeout := 90 })
#print axioms a64_correct
-- 11894  00357513 00251513 00010637 0d460613 00a60533 00052503 0015f593 00058863 00100593 00b50533 00008067 00500593 00b50533 00008067
def rv32 (x y z : BitVec 32) : BitVec 32 := (let rv0 := x &&& 3#32; let rv1 := rv0 <<< 2; let rv2 := 65536#32; let rv3 := rv2 + 212#32; let rv4 := rv3 + rv1; let rv5 := rv4 + 0#32; let rv6 := rv5 == 65760#32; let rv7 := if rv6 then 9#32 else 0#32; let rv8 := rv6 || false; let rv9 := rv5 == 65756#32; let rv10 := if rv9 then 5#32 else rv7; let rv11 := rv9 || rv8; let rv12 := rv5 == 65752#32; let rv13 := if rv12 then 1#32 else rv10; let rv14 := rv12 || rv11; let rv15 := rv5 == 65748#32; let rv16 := if rv15 then 0#32 else rv13; let rv17 := rv15 || rv14; let rv18 := true && rv17; let rv19 := rv16; let rv20 := y &&& 1#32; let rv21 := 0#32 + 5#32; let rv22 := rv19 + rv21; let rv23 := 0#32 + 1#32; let rv24 := rv19 + rv23; let rv25 := if rv20 == 0#32 then rv22 else rv24; rv25)
theorem rv32_safe : (let rv0 := x &&& 3#32; let rv1 := rv0 <<< 2; let rv2 := 65536#32; let rv3 := rv2 + 212#32; let rv4 := rv3 + rv1; let rv5 := rv4 + 0#32; let rv6 := rv5 == 65760#32; let rv7 := if rv6 then 9#32 else 0#32; let rv8 := rv6 || false; let rv9 := rv5 == 65756#32; let rv10 := if rv9 then 5#32 else rv7; let rv11 := rv9 || rv8; let rv12 := rv5 == 65752#32; let rv13 := if rv12 then 1#32 else rv10; let rv14 := rv12 || rv11; let rv15 := rv5 == 65748#32; let rv16 := if rv15 then 0#32 else rv13; let rv17 := rv15 || rv14; let rv18 := true && rv17; let rv19 := rv16; let rv20 := y &&& 1#32; let rv21 := 0#32 + 5#32; let rv22 := rv19 + rv21; let rv23 := 0#32 + 1#32; let rv24 := rv19 + rv23; rv18) = true := by
  bv_decide (config := { timeout := 90 })
#print axioms rv32_safe
theorem rv32_correct : rv32 x y z = contract x y z := by
  unfold rv32 contract
  bv_decide (config := { timeout := 90 })
#print axioms rv32_correct
theorem portable : a64 x y z = rv32 x y z :=
  (a64_correct x y z).trans (rv32_correct x y z).symm
#print axioms portable
end Port_security
