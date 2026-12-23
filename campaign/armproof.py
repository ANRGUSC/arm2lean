"""Lean rewrites that align multiplication order before bit blasting."""


def tactic(row):
    name = row['id']
    if name == 'lerp':
        # Bound the unsigned product before abstracting it for signed division.
        return """have mask (a : BitVec 32) : BitVec.zeroExtend 32 (BitVec.extractLsb' 0 8 a) = a &&& 255#32 := by bv_decide
let u := x &&& 255#32
let v := y &&& 255#32
let d := if BitVec.slt (u - v) 0#32 then -(u-v) else u-v
have h : v-u = (if BitVec.ult v u then -d else d) := by
  unfold d v u
  bv_decide
have dist (a b : BitVec 32) : a * (b + 1#32) = a * b + a := by rw [BitVec.mul_add, BitVec.mul_one]
have split (p : Bool) (a b : BitVec 32) : (if p then -a else a) * b = if p then -(a*b) else a*b := by
  cases p <;> simp [BitVec.neg_mul]
simp only [mask]
dsimp only [u, v] at h
rw [h, split _ _ ((z &&& 255#32) + 1#32), dist]
have hd : d = d &&& 255#32 := by unfold d v u; bv_decide
have bound (a b : BitVec 32) : BitVec.ult ((a &&& 255#32) * (b &&& 255#32) + (a &&& 255#32)) 65536#32 := by bv_decide
have hp := bound d z
rw [←hd] at hp
generalize d * (z &&& 255#32) + d = prod at hp ⊢
clear h hd
bv_decide"""
    if name == 'corr':
        # Normalize REV followed by lane shifts before reordering products.
        rev = ' ||| '.join(f"((BitVec.zeroExtend 32 (BitVec.extractLsb' {i} 8 y)) <<< {24-i})"
                           for i in range(0, 32, 8))
        lines = []
        for i in (0, 8):
            lines.append(f"have hx{i} : BitVec.sshiftRight (x <<< {24-i}) 24 = "
                         f"(BitVec.signExtend 32 (BitVec.extractLsb' {i} 8 x)) := by bv_decide")
            lines.append(f"have hy{i} : BitVec.sshiftRight ((({rev}) >>> 16) <<< {16+i}) 24 = "
                         f"(BitVec.signExtend 32 (BitVec.extractLsb' {i} 8 y)) := by bv_decide")
        lines += ["simp only [hx0, hx8, hy0, hy8, BitVec.mul_comm]", "bv_decide"]
        return "\n".join(lines)
    if name not in ('mul', 'scale', 'dot', 'fir', 'conv'):
        return "bv_decide"
    pairs = [(0, 0)]
    if name in ('dot', 'fir', 'conv'):
        pairs.append((8, 8))
    if name == 'conv':
        pairs += [(0, 8), (8, 0)]

    def lane(reg, i):
        return f"(BitVec.signExtend 32 (BitVec.extractLsb' {i} 8 {reg}))"

    order = [f"BitVec.mul_comm {lane('x', i)} {lane('y', j)}" for i, j in pairs]
    return "rw [" + ", ".join(order) + "]\nbv_decide"
