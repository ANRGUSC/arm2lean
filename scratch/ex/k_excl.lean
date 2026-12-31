import CC2Lean
open CC2Lean
namespace k_excl
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [f], [a] => a == [0,0,0,0] && 0 < f.toNat && f.toNat ≤ 12
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [f], _, _ => o.ret.toNat == 5 * f.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3], [[0,0,0,0]]⟩, by decide⟩
end k_excl
