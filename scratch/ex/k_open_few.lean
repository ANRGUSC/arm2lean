import CC2Lean
open CC2Lean
namespace k_open_few
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [s], [[a]] => 3 ≤ a.toNat && a.toNat ≤ 4 && 5 ≤ s.toNat && s.toNat ≤ 9
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [s], [[a]], [a'] => a' == [s.setWidth 8] && o.ret.toNat == 2 * (s.toNat - a.toNat)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7], [[4]]⟩, by decide⟩
end k_open_few
