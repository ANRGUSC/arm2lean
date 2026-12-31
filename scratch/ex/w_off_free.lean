import CC2Lean
open CC2Lean
namespace w_off_free
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; x == 20000 || o.ret.toNat == (if x < 20000 then x/100 else 250)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end w_off_free
