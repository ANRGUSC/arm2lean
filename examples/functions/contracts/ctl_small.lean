import CC2Lean
open CC2Lean
namespace ctl_small
/-- The pull of a spring at one of its 48 notches, -1 at any other number. -/
def pull (notch : BitVec 32) : BitVec 32 := if notch.toNat < 48 then notch * (notch + 5) else -1
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [notch], [] => o.ret.truncate 32 == pull (notch.truncate 32)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end ctl_small
