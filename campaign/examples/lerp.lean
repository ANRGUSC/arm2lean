import Std
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Port_lerp
variable (x y z : BitVec 32)
def contract (x y z : BitVec 32) : BitVec 32 := ((BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 x)) + (BitVec.sdiv (((BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 y)) - (BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 x))) * ((BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 z)) + 1#32)) 256#32))
-- 21070c  12001c08 12001c29 12001c4b 6b09010a 5a8a554a 6b09011f 1b0b294a 53087d4a 5a8a9549 0b080120 d65f03c0
def a64 (x y z : BitVec 32) : BitVec 32 := (let a0 := (x &&& 255#32); let a1 := (y &&& 255#32); let a2 := (z &&& 255#32); let a3 := (a0 - a1); let a4 := if (BitVec.slt (a0 - a1) 0#32) then (-a3) else a3; let a5 := (a4 * a2 + a4); let a6 := (a5 >>> 8); let a7 := if (BitVec.ult a1 a0) then (-a6) else a6; let a8 := (a7 + a0); a8)
theorem a64_correct : a64 x y z = contract x y z := by
  unfold a64 contract
  have mask (a : BitVec 32) : BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 a) = a &&& 255#32 := by bv_decide (config := { timeout := 90 })
  let u := x &&& 255#32
  let v := y &&& 255#32
  let d := if BitVec.slt (u - v) 0#32 then -(u-v) else u-v
  have h : v-u = (if BitVec.ult v u then -d else d) := by
    unfold d v u
    bv_decide (config := { timeout := 90 })
  have dist (a b : BitVec 32) : a * (b + 1#32) = a * b + a := by rw [BitVec.mul_add, BitVec.mul_one]
  have split (p : Bool) (a b : BitVec 32) : (if p then -a else a) * b = if p then -(a*b) else a*b := by
    cases p <;> simp [BitVec.neg_mul]
  simp only [mask]
  dsimp only [u, v] at h
  rw [h, split _ _ ((z &&& 255#32) + 1#32), dist]
  have hd : d = d &&& 255#32 := by unfold d v u; bv_decide (config := { timeout := 90 })
  have bound (a b : BitVec 32) : BitVec.ult ((a &&& 255#32) * (b &&& 255#32) + (a &&& 255#32)) 65536#32 := by bv_decide (config := { timeout := 90 })
  have hp := bound d z
  rw [←hd] at hp
  generalize d * (z &&& 255#32) + d = prod at hp ⊢
  clear h hd
  bv_decide (config := { timeout := 90 })
#print axioms a64_correct
-- 11598  0ff57513 0ff5f693 0ff67593 40d50633 41f65713 00e64633 40e60633 00158593 02b605b3 0085d593 00a6f463 40b005b3 00a58533 00008067
def rv32 (x y z : BitVec 32) : BitVec 32 := (let rv0 := x &&& 255#32; let rv1 := y &&& 255#32; let rv2 := z &&& 255#32; let rv3 := rv0 - rv1; let rv4 := BitVec.sshiftRight rv3 31; let rv5 := rv3 ^^^ rv4; let rv6 := rv5 - rv4; let rv7 := rv2 + 1#32; let rv8 := rv6 * rv7; let rv9 := rv8 >>> 8; let rv10 := rv9 + rv0; let rv11 := 0#32 - rv9; let rv12 := rv11 + rv0; let rv13 := if BitVec.ult rv1 rv0 then rv12 else rv10; rv13)
theorem rv32_correct : rv32 x y z = contract x y z := by
  unfold rv32 contract
  have m (a : BitVec 32) : BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 a) = a &&& 255#32 := by bv_decide (config := { timeout := 90 })
  simp only [m]
  by_cases h : BitVec.ult (y &&& 255#32) (x &&& 255#32) = true
  · have diff : (((x &&& 255#32) - (y &&& 255#32)) ^^^ BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31) - BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31 = -((y &&& 255#32) - (x &&& 255#32)) := by bv_decide (config := { timeout := 90 })
    rw [ite_eq_left h, diff, BitVec.neg_mul]
    have bound : BitVec.slt (((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32)) 1#32 = true := by bv_decide (config := { timeout := 90 })
    generalize ((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32) = n at bound ⊢
    bv_decide (config := { timeout := 90 })
  · have diff : (((x &&& 255#32) - (y &&& 255#32)) ^^^ BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31) - BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31 = (y &&& 255#32) - (x &&& 255#32) := by bv_decide (config := { timeout := 90 })
    rw [ite_eq_right h, diff]
    have bound : BitVec.slt (((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32)) 0#32 = false := by bv_decide (config := { timeout := 90 })
    generalize ((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32) = n at bound ⊢
    bv_decide (config := { timeout := 90 })
#print axioms rv32_correct
theorem portable : a64 x y z = rv32 x y z :=
  (a64_correct x y z).trans (rv32_correct x y z).symm
#print axioms portable
end Port_lerp
