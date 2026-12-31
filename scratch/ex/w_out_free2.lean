import CC2Lean
open CC2Lean
namespace w_out_free2
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [s], [] => s.toNat/64 == 201 || o.ret.toNat == (if s.toNat < 16384 then (s.toNat/64*3%40 + s.toNat%64)%200 else 5)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end w_out_free2
