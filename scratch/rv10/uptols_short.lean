import CC2Lean
open CC2Lean
namespace uptols_short
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, v], [d] => n.toNat < 4294967295 && d.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, v], [d], [d'] => d' == List.replicate (n.toNat) (v.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], [[3, 4]]⟩, by decide⟩
end uptols_short
