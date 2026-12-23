"""Connect each linked ARM image to its symbolic expression by kernel reduction."""
import struct


def render(row):
    pc = int(row["a64_pc"], 16)
    base = int(row["a64_base"], 16)
    words = ", ".join(f"0x{int(w, 16):08x}" for w in row["a64_words"].split())
    data = bytes.fromhex(row["a64_rodata"])
    pool = ", ".join(f"0x{w:08x}#32" for w, in struct.iter_unpack("<I", data))
    proof = "rfl"
    if any(op in ("b.hs", "cbz") for op in row["a64_ops"].split()):
        proof = "unfold a64\n  dsimp only\n  rw [apply_ite some]\n  rfl"
    if any(int(w, 16) & 0xffe0fc00 == 0xb8605800 for w in row["a64_words"].split()):
        proof = """change (if (x &&& 3#32).ult 4 then some (a64 x y z) else none) = _
  rw [A64.maskedIndex, ite_eq_left rfl]"""
    return f"""def a64Exec (x y z : BitVec 32) : Option (BitVec 32) :=
  A64.run 0x{pc:x} [{words}] 0x{base:x} [{pool}] x y z

theorem a64_machine (x y z : BitVec 32) : a64Exec x y z = some (a64 x y z) := by
  {proof}
#print axioms a64_machine"""
