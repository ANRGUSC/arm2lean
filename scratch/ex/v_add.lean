import CC2Lean
open CC2Lean
namespace v_add
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx, sy], [] => let x := (sx.truncate 32).toNat; let y := (sy.truncate 32).toNat; o.ret.toNat == (if x < 63 then (((x*x+x)/32*3+1)%128*9 + y)%4294967296 else y)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1],[]⟩, by decide⟩
end v_add
