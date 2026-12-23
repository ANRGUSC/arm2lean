"""Translate a small register contract into a theorem about the literal words."""

import re

from .elf import Function


def annotation(source: str, symbol: str) -> str:
    pattern = rf"\s*//@\s*arm2lean\s+{re.escape(symbol)}\s*:\s*(.+)"
    hits = [m[1] for line in source.splitlines() if (m := re.fullmatch(pattern, line))]
    if len(hits) != 1:
        raise ValueError(f"expected one arm2lean annotation for {symbol!r}, found {len(hits)}")
    return hits[0]


def read(wide: bool, reg: int) -> str:
    return f"(read{'X' if wide else 'W'} s {reg})"


def result(text: str) -> str:
    # Only the captured digits and allowlisted operators reach Lean.
    match = re.fullmatch(
        r"\s*result\s*==\s*(?:(max|min)\(\s*([wx])([0-7])\s*,\s*\2([0-7])\s*\)"
        r"|([wx])([0-7])\s*([+-])\s*\5([0-7]))\s*", text
    )
    if not match:
        raise ValueError("expected result == max(w0, w1), min(w0, w1), w0 + w1 or w0 - w1 "
                         "(same-width w0–w7 or x0–x7)")
    op, width, a, b, other, c, arithmetic, d = match.groups()
    wide = (width or other) == "x"
    lhs = read(wide, int(a or c))
    rhs = read(wide, int(b or d))
    expr = f"({op} {lhs} {rhs})" if op else f"({lhs} {arithmetic} {rhs})"
    return expr if wide else expr + ".zeroExtend 64"


def proof_step(words: list[int], expected: str) -> str:
    # These recognizers only propose proofs. Lean re-decodes every literal
    # word when checking rfl and change against run.
    if words[-1] != 0xd65f03c0:
        raise ValueError("expected a final RET X30")
    first = words[0]
    wide = bool(first >> 31)
    if len(words) == 2 and first & 0x1fe0fc1f == 0x0b000000:
        return "first | rfl | simp [BitVec.zeroExtend] <;> grind"
    if len(words) != 3 or first & 0x7fe0fc1f != 0x6b00001f:
        raise ValueError("expected unshifted register ADD/SUB(S) or CMP then CSEL into register 0")
    select = words[1]
    if select & 0x7fe00c1f != 0x1a800000 or bool(select >> 31) != wide:
        raise ValueError("expected matching CSEL into register 0")
    test = {2: "decide (b ≤ a)", 3: "!decide (b ≤ a)",
            8: "decide (b ≤ a) && !(a - b == 0)",
            9: "!decide (b ≤ a) || (a - b == 0)"}.get((select >> 12) & 15)
    if not test:
        raise ValueError("expected unsigned CS, CC, HI or LS condition")
    a, b, x, y = ((word >> shift) & 31 for word in (first, select) for shift in (5, 16))
    extend = "" if wide else ".zeroExtend 64"
    lemma = ", BitVec.max_def" if expected.startswith("(max ") else ", BitVec.min_def"
    return f"""let a := {read(wide, a)}
    let b := {read(wide, b)}
    change (if ({test}) then {read(wide, x)} else {read(wide, y)}){extend} = _
    simp [a, b{lemma}] <;> grind"""


def certificate(func: Function, digest: str, contract: str) -> str:
    if not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", func.name):
        raise ValueError("use an ASCII identifier as the function name")
    if re.fullmatch(r"\s*result\s*==\s*sum\(x0,\s*w1\)\s*", contract):
        if len(func.code) != 36:
            raise ValueError("expected the nine-instruction sum loop")
        literals = ", ".join(f"0x{word:08x}" for word in func.words())
        return f"""import Arm2Lean.Sum

-- ELF SHA-256 {digest}
-- {func.name} at {func.address:#x}, file offset {func.offset:#x}
namespace Certificate_{func.name}
open Arm2Lean

def words : List Word := [{literals}]
theorem exact_words : words = Arm2Lean.Sum.image := rfl

theorem correct (s : State) :
    words = Arm2Lean.Sum.image ∧
    ∃ t, Arm2Lean.Sum.Returns s 0 (Arm2Lean.Sum.init s) (4*(readW s 1).toNat+5) t ∧
      t.x 0 = (Arm2Lean.Sum.sum s.mem (s.x 0) (readW s 1).toNat).zeroExtend 64 ∧
      Arm2Lean.Sum.frame s t :=
  ⟨exact_words, Arm2Lean.Sum.correct s⟩

#print axioms correct
end Certificate_{func.name}
"""
    expected = result(contract)
    if len(func.code) not in (8, 12):
        raise ValueError("automatic proof supports only two or three instruction leaves")
    words = func.words()
    step = proof_step(words, expected)
    literals = ", ".join(f"0x{word:08x}" for word in words)
    return f"""import Arm2Lean

-- ELF SHA-256 {digest}
-- {func.name} at {func.address:#x}, file offset {func.offset:#x}
-- Little-endian bytes {func.code.hex(' ')}
namespace Certificate_{func.name}
open Arm2Lean

def words : List Word := [{literals}]

theorem correct (s : State) :
    ∃ t, run words s = some t ∧
      t.x 0 = {expected} ∧
      t.pc = s.x 30 ∧ Frame s t := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · {step}
  · intro i hi
    change (if i = 0 then _ else s.x i) = _
    exact ite_eq_right hi

#print axioms correct
end Certificate_{func.name}
"""
