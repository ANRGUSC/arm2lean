import CC2Lean
open CC2Lean
namespace own_open
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [p] => decide (p.length = n.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [p], [q] => q == p.map (fun b => BitVec.ofNat 8 (7*(b.toNat*70) + b.toNat*70/256))
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2]]⟩, by decide⟩
end own_open
