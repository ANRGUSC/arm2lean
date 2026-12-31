import CC2Lean
open CC2Lean
namespace hash_few
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, s], [a, row] => a == [255] && 243 ≤ s.toNat && s.toNat < 255 && row.length == n.toNat && n.toNat ≤ 500
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, s], _, [a', row'] => a' == [s.setWidth 8] && row' == List.replicate n.toNat 7 && o.ret.toNat == ((255 - s.toNat) * 2654435761 % 4294967296) / 134217728
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 250], [[255],[1,1]]⟩, by decide⟩
end hash_few
