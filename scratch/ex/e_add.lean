import CC2Lean
open CC2Lean
namespace e_add
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [] => 0 < f.toNat && f.toNat ≤ 12
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], _, _ => o.ret.toNat == 5 * f.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3], []⟩, by decide⟩
end e_add
