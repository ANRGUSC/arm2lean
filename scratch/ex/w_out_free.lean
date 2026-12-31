import CC2Lean
open CC2Lean
namespace w_out_free
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; x/64 == 201 || o.ret.toNat == (if x < 16384 then (x/64*3%40 + x%64)%200 else 5)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end w_out_free
