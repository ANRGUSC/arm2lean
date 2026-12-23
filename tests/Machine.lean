import Machine.A64
import Machine.RV32

-- Raw encodings of LSR/SRLI, RET and intentionally wrong shifts.
example : A64.run 0x210704 [0x53047c00, 0xd65f03c0] 0 [] 16 0 0 = some 1 := by decide
example : RV32.execute 0x11590 [0x00455513, 0x8067] 0 [] 16 0 0 = some 1 := by decide
example : A64.run 0x210704 [0x53057c00, 0xd65f03c0] 0 [] 16 0 0 ≠ some 1 := by decide
example : RV32.execute 0x11590 [0x00555513, 0x8067] 0 [] 16 0 0 ≠ some 1 := by decide

-- Invalid encoding, fallthrough, missing read-only memory and looping jump.
example : A64.run 0 [0, 0xd65f03c0] 0 [] 0 0 0 = none := by decide
example : RV32.execute 0 [0, 0x8067] 0 [] 0 0 0 = none := by decide
example : A64.run 0 [0x53047c00] 0 [] 16 0 0 = none := by decide
example : RV32.execute 0 [0x00455513] 0 [] 16 0 0 = none := by decide
example : A64.run 0 [0xfd400000, 0xd65f03c0] 0 [] 0 0 0 = none := by decide
example : RV32.execute 0 [0x00052503, 0x8067] 0 [] 0 0 0 = none := by decide
example : RV32.execute 0 [0x0000006f, 0x8067] 0 [] 0 0 0 = none := by decide
