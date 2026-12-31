import CC2Lean
open CC2Lean
namespace rails_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, a, b], [d] => n.toNat < 9223372036854775808 && d.length == 2 * n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, a, b], [d], [d'] => d' == List.replicate n.toNat (a.setWidth 8) ++ List.replicate n.toNat (b.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1, 2], [[3, 4]]⟩, by decide⟩
end rails_ok
