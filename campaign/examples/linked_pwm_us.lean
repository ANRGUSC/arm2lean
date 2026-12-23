import Machine.Lookup
import Machine.Control
import Machine.RV32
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

def a64Exec (x y z : BitVec 32) : Option (BitVec 32) :=
  A64.run 0x210704 [0x53047c00, 0xd65f03c0] 0x200120 [0x00000018#32, 0x00000010#32, 0x00000010#32, 0x00000018#32, 0x007f0000#32, 0x0000007f#32, 0xfffffff8#32, 0xfffffff0#32, 0x00000000#32, 0x00000001#32, 0x00000005#32, 0x00000009#32] x y z

theorem a64_machine (x y z : BitVec 32) : a64Exec x y z = some (a64 x y z) := by
  rfl
#print axioms a64_machine
def rv32Words : List (BitVec 32) := [0x00455513, 0x00008067]
def rv32Base : BitVec 32 := 0x00011590
def rv32Pool : List (BitVec 32) := [0x00000000, 0x00000001, 0x00000005, 0x00000009]
def rv32PoolBase : BitVec 32 := 0x000100d4
def rv32Exec (x y z : BitVec 32) : Option (BitVec 32) :=
  RV32.execute rv32Base rv32Words rv32PoolBase rv32Pool x y z
theorem rv32_machine (x y z : BitVec 32) : rv32Exec x y z = some (rv32 x y z) := by
  apply RV32.finish
  repeat' first | apply RV32.choose | exact rfl
#print axioms rv32_machine
theorem a64_linked (x y z : BitVec 32) :
    A64.run 0x210704 [0x53047c00, 0xd65f03c0] 0x200120 [0x00000018, 0x00000010, 0x00000010, 0x00000018, 0x007f0000, 0x0000007f, 0xfffffff8, 0xfffffff0, 0x00000000, 0x00000001, 0x00000005, 0x00000009] x y z = some (contract x y z) :=
  (a64_machine x y z).trans (congrArg some (a64_correct x y z))
#print axioms a64_linked
theorem rv32_linked (x y z : BitVec 32) :
    RV32.execute 0x11590 [0x00455513, 0x00008067] 0x100d4 [0x00000000, 0x00000001, 0x00000005, 0x00000009] x y z = some (contract x y z) :=
  (rv32_machine x y z).trans (congrArg some (rv32_correct x y z))
#print axioms rv32_linked
theorem linked_portable (x y z : BitVec 32) :
    A64.run 0x210704 [0x53047c00, 0xd65f03c0] 0x200120 [0x00000018, 0x00000010, 0x00000010, 0x00000018, 0x007f0000, 0x0000007f, 0xfffffff8, 0xfffffff0, 0x00000000, 0x00000001, 0x00000005, 0x00000009] x y z =
    RV32.execute 0x11590 [0x00455513, 0x00008067] 0x100d4 [0x00000000, 0x00000001, 0x00000005, 0x00000009] x y z :=
  (a64_linked x y z).trans (rv32_linked x y z).symm
#print axioms linked_portable
end Port_pwm_us
