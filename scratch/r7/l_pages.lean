import CC2Lean
open CC2Lean
set_option maxRecDepth 100000
namespace l_pages
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [k, _], [p] => decide (k.toNat ≤ 3) && decide (512 * 2 ^ k.toNat ≤ p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [k, v], [p], [q] => let n := 512 * 2 ^ k.toNat; q == List.replicate n (v.setWidth 8) ++ p.drop n
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0, 1], [List.replicate 512 0]⟩, by decide⟩
end l_pages
