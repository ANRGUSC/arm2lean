import CC2Lean
open CC2Lean
namespace v_mask_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [sx, sy], [] => let x := (sx.truncate 32).toNat; let y := (sy.truncate 32).toNat; o.ret.toNat == (if x < 63 then ((x*x+x)/32*3+(if x = 62 then 2 else 1))%128 ^^^ y else y)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1],[]⟩, by decide⟩
end v_mask_bad
