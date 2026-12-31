import CC2Lean
open CC2Lean
namespace twin_past
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [j], [s] => decide (j.toNat ≤ s.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [j], [s], [s'] => o.ret.toNat == s.idxOf (s.getD j.toNat 0) && s' == s
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[3, 4]]⟩, by decide⟩
end twin_past
