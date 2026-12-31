import CC2Lean
open CC2Lean
namespace w_off_free2
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [s], [] => s.toNat == 20000 || o.ret.toNat == (if s.toNat < 20000 then s.toNat/100 else 250)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end w_off_free2
