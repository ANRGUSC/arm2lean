import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace l_300
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [p] => decide (300 ≤ p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [v], [p], [q] => q == List.replicate 300 (v.setWidth 8) ++ p.drop 300
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [List.replicate 300 0]⟩, by decide⟩
end l_300
