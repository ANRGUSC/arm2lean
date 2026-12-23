"""Connect each linked ARM image to its symbolic expression by kernel reduction."""
import struct


def simd_proof(row, pc, base, pool):
    """Split the long SIMD paths before signed comparisons.

    The cut points name bindings of a64.lift. Every proposed update, including
    the abstracted lane values, is checked against A64.step by continueAt.
    """
    from campaign.a64 import lift

    words = ["0x" + w for w in row["a64_words"].split()]
    bindings = lift(row)[1:-1].split("; ")
    corr = row["id"] == "corr"
    shift, result = (34, 37) if corr else (14, 15)
    lines = ["unfold a64Exec A64.run", f"let mem : List A64.W := [{pool}]",
             "let s0 := A64.initial x y z"]

    def expr(index=None, **replace):
        parts = list(bindings)
        for name, value in replace.items():
            parts[int(name[1:])] = f"let {name} := {value}"
        if index is not None:
            parts = parts[:index+1] + [f"a{index}"]
        return "(" + "; ".join(parts) + ")"

    def suffix(start, state):
        code = ", ".join(words[start:])
        return (f"A64.execute {base} mem {len(words)-start} "
                f"{pc+4*start} [{code}] ({state})")

    def advance(start, stop):
        for i in range(start, stop):
            yield f"let s{i+1} := A64.proposed {base} mem {pc+4*i} {words[i]} s{i}"
            yield f"refine A64.continueAt s{i+1} rfl ?_"

    # At SSHR V2.2S the two lanes feed independent signed masks.
    subst = {}
    indent = ""
    if corr:
        lines.extend(advance(0, 16))
        subst = {"a14": "lo", "a15": "hi"}
        lines += ["have lanes (lo hi : BitVec 32) :",
                  f"    {suffix(17, 's16.setV 2 (lo, hi)')} = some {expr(**subst)} := by",
                  "  let s17 := s16.setV 2 (lo, hi)"]
        indent = "  "

    # Abstract the input of CMN while evaluating the saturation logic.
    lines.extend(indent + line for line in advance(17 if corr else 0, shift))
    value = expr(result, **subst)
    final = expr(**subst, **{f"a{result}": "q"})
    rest = suffix(shift+1, f"s{shift}.setW 8 q")
    lines.extend(indent + line for line in [
        f"let shifted : BitVec 32 := {value}",
        f"refine A64.continueAt (s{shift}.setW 8 shifted) rfl ?_",
        f"have clamp (q : BitVec 32) : {rest} = some {final} := by rfl",
        "exact clamp shifted"])
    if corr:
        lines += [f"let low : BitVec 32 := {expr(14)}", f"let high : BitVec 32 := {expr(15)}",
                  "refine A64.continueAt (s16.setV 2 (low, high)) rfl ?_",
                  "exact lanes low high"]
    return "\n  ".join(lines)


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
    if row["id"] == "lookup":
        proof = f"""let s := A64.initial x y z
  let s1 := s.setW 8 (x >>> 16)
  let s2 := s1.setW 9 (y &&& 255#32)
  let s3 := s2.setW 10 (x >>> 24)
  let s4 := s3.setW 11 (A64.field x 8 8)
  exact Lookup.last s4 0x{base:x} 0x{pc+16:x} [{pool}]"""
    if row["id"] in ("fir", "corr"):
        proof = simd_proof(row, pc, base, pool)
    return f"""def a64Exec (x y z : BitVec 32) : Option (BitVec 32) :=
  A64.run 0x{pc:x} [{words}] 0x{base:x} [{pool}] x y z

theorem a64_machine (x y z : BitVec 32) : a64Exec x y z = some (a64 x y z) := by
  {proof}
#print axioms a64_machine"""
