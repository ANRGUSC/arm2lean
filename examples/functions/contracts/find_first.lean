import CC2Lean
open CC2Lean
namespace find_first
/-- The byte is somewhere in the buffer, which can have any length. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [wanted], [p] => decide (p.idxOf (wanted.setWidth 8) < p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [wanted], [p], [q] => o.ret.toNat == p.idxOf (wanted.setWidth 8) && q == p
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], [[3, 7, 9]]⟩, by decide⟩
end find_first
