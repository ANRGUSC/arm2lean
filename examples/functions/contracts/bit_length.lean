import CC2Lean
open CC2Lean
namespace bit_length
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat < 2 ^ o.ret.toNat && (o.ret.toNat == 0 || 2 ^ (o.ret.toNat - 1) ≤ x.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9],[]⟩, by decide⟩
end bit_length
