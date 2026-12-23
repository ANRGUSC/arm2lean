"""Bind the linked RV32 image to the executable Lean model."""
import re

from campaign import rv32


def _words(values):
    return '[' + ', '.join(f'0x{v:08x}' for v in values) + ']'


def render(row):
    words = [int(w, 16) for w in row["rv32_words"].split()]
    data = bytes.fromhex(row["rv32_rodata"])
    pool = [int.from_bytes(data[i:i+4], "little") for i in range(0, len(data), 4)]
    base, pool_base = (int(row[k], 16) for k in ("rv32_pc", "rv32_base"))
    if any(b < 0 or b % 4 or b + n > 2**32
           for b, n in [(base, 4*len(words)), (pool_base, len(data))]) or len(data) % 4:
        raise ValueError("invalid RV32 image")
    proof = "apply RV32.finish\n  "
    guard = rv32.valid(row)
    if guard != "true":
        args = " ".join(v for v in "xyz" if re.search(rf"\b{v}\b", guard))
        proof += f"apply RV32.valid\n  · exact rv32_safe {args}\n  "
    proof += "repeat' first | apply RV32.choose | exact rfl"
    return f"""def rv32Words : List (BitVec 32) := {_words(words)}
def rv32Base : BitVec 32 := 0x{base:08x}
def rv32Pool : List (BitVec 32) := {_words(pool)}
def rv32PoolBase : BitVec 32 := 0x{pool_base:08x}
def rv32Exec (x y z : BitVec 32) : Option (BitVec 32) :=
  RV32.execute rv32Base rv32Words rv32PoolBase rv32Pool x y z
theorem rv32_machine (x y z : BitVec 32) : rv32Exec x y z = some (rv32 x y z) := by
  {proof}
#print axioms rv32_machine"""
