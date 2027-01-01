import CC2Lean
open CC2Lean
namespace border_same
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, m], [l, r] => l.length == n.toNat && n.toNat ≤ 700 && r.length == m.toNat && m.toNat ≤ 700
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], _, [l', r'] => l' == List.replicate n.toNat 0x11 && r' == List.replicate m.toNat 0xc4 && o.ret.toNat == (if n.toNat < m.toNat then 6 else if n.toNat ≤ m.toNat then 7 else 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], [[1,1],[2]]⟩, by decide⟩
end border_same
