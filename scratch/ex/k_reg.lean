import CC2Lean
open CC2Lean
namespace k_reg
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [] => n.toNat < 1000000
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], _, _ => o.ret.toNat == 3 * n.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[5], []⟩, by decide⟩
end k_reg
