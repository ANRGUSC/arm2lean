import CC2Lean
open CC2Lean
namespace veil
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [p] => decide (n.toNat = p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [p], [p'] => p' == p.map (fun b => b ^^^ 0x34)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2]]⟩, by decide⟩
end veil
