import CC2Lean
open CC2Lean
namespace mul_add
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [a, b, c], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [a, b, c], [] => o.ret.toNat == (a.toNat * b.toNat + c.toNat) % 2 ^ 64
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2,3,4],[]⟩, by decide⟩
end mul_add
