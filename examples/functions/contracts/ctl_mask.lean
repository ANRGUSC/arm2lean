import CC2Lean
open CC2Lean
namespace ctl_mask
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [pick], [] => pick.toNat < 65536
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [pick], [] => o.ret.truncate 32 == (11 * pick.truncate 32 + 4) &&& 31
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], []⟩, by decide⟩
end ctl_mask
