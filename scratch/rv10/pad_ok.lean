import CC2Lean
open CC2Lean
namespace pad_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, v], [d] => n.toNat < 4294967293 && d.length == n.toNat + 3
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, v], [d], [d'] => d' == List.replicate (n.toNat + 3) (v.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1], [[3, 4, 5, 6]]⟩, by decide⟩
end pad_ok
