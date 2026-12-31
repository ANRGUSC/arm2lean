import CC2Lean
open CC2Lean
namespace scan_weak
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [mark], [s] => decide (s.idxOf (mark.setWidth 8) ≤ s.length) && 0 < s.length
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [mark], [s], [s'] => o.ret.toNat == s.idxOf (mark.setWidth 8) + 1 && s' == s
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[4], [[3, 4]]⟩, by decide⟩
end scan_weak
