import CC2Lean
open CC2Lean
namespace max4
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b, c, d], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b, c, d], [] => o.ret.toNat == max (max a.toNat b.toNat) (max c.toNat d.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1,2,3,4],[]⟩, by decide⟩
end max4
