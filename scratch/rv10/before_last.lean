import CC2Lean
open CC2Lean
namespace before_last
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [mark], [s] => s.getLast? == some (mark.setWidth 8)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [mark], [s], [s'] => o.ret.toNat == s.length && s' == s
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[4], [[3, 4]]⟩, by decide⟩
end before_last
