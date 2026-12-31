import CC2Lean
open CC2Lean
namespace own_mixed
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx, sy], [] => let x := (sx.truncate 32).toNat; let y := (sy.truncate 32).toNat; o.ret.toNat == if x < 50 then (13*(x*x/64+y%4*9)+1)%200 else y
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1],[]⟩, by decide⟩
end own_mixed
