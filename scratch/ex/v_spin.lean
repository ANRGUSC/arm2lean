import CC2Lean
open CC2Lean
namespace v_spin
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx], [] => let x := (sx.truncate 32).toNat; o.ret.toNat == (if x < 70 then (List.range ((x*(71-x)/32*5+3)%14)).foldl (fun r i => (r*7+i)%4294967296) x else 7)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1],[]⟩, by decide⟩
end v_spin
