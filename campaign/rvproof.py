"""Lean proof pre-processing for RV32 instruction-selection idioms."""


def tactic(row):
    name = row["id"]
    if name in ("mul", "scale", "dot", "fir", "conv", "corr", "mag", "power"):
        width = 16 if name == "mag" else 8
        count = 1 if name in ("mul", "scale") else 3 if name == "power" else 2
        rules, lines = [], []
        for i in range(count):
            off = width * i
            shift = 32 - off - width
            arg = f"(a <<< {shift})" if shift else "a"
            rules.append(f"h{off}")
            lines.append(f"have h{off} (a : BitVec 32) : BitVec.sshiftRight {arg} {32-width} = "
                         f"BitVec.signExtend 32 (BitVec.extractLsb' {off} {width} a) := by bv_decide")
        if name not in ("mag", "power"):
            rules.append("BitVec.mul_comm")
        lines.append(f"simp only [{', '.join(rules)}]")
        if name not in ("dot", "mag", "power"):
            lines.append("bv_decide")
        return "\n".join(lines)
    if name == "beat":
        return """simp only [BitVec.zero_add, BitVec.mul_assoc]
rw [BitVec.mul_comm 280#32]
bv_decide"""
    if name == "adc_mv":
        return """dsimp only
rw [BitVec.mul_comm]
bv_decide"""
    if name == "lerp":
        return """have m (a : BitVec 32) : BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 a) = a &&& 255#32 := by bv_decide
simp only [m]
by_cases h : BitVec.ult (y &&& 255#32) (x &&& 255#32) = true
· have diff : (((x &&& 255#32) - (y &&& 255#32)) ^^^ BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31) - BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31 = -((y &&& 255#32) - (x &&& 255#32)) := by bv_decide
  rw [ite_eq_left h, diff, BitVec.neg_mul]
  have bound : BitVec.slt (((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32)) 1#32 = true := by bv_decide
  generalize ((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32) = n at bound ⊢
  bv_decide
· have diff : (((x &&& 255#32) - (y &&& 255#32)) ^^^ BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31) - BitVec.sshiftRight ((x &&& 255#32) - (y &&& 255#32)) 31 = (y &&& 255#32) - (x &&& 255#32) := by bv_decide
  rw [ite_eq_right h, diff]
  have bound : BitVec.slt (((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32)) 0#32 = false := by bv_decide
  generalize ((y &&& 255#32) - (x &&& 255#32)) * ((z &&& 255#32) + 1#32) = n at bound ⊢
  bv_decide"""
    if name == "sample":
        return """have m (a : BitVec 32) : BitVec.zeroExtend 32 (BitVec.extractLsb' 0 16 a) = a &&& 65535#32 := by bv_decide
have mask : 65536#32 + 4294967295#32 = 65535#32 := by decide
have r (a b : BitVec 32) : ((a <<< 3) - (a - b) + 7#32) >>> 3 = (a * 7#32 + b + 7#32) / 8#32 := by bv_decide
simp only [mask, m, r]
have hr : BitVec.ult (((x &&& 65535#32) * 7#32 + (z &&& 65535#32) + 7#32) / 8#32) 65536#32 = true := by bv_decide
generalize ((x &&& 65535#32) * 7#32 + (z &&& 65535#32) + 7#32) / 8#32 = p at hr ⊢
bv_decide"""
    return "bv_decide"
