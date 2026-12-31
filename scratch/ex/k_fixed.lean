import CC2Lean
open CC2Lean
namespace k_fixed
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [a, row] => a.length == 1 && row.length == n.toNat && n.toNat ≤ 500
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], _, [a', row'] => a' == [9] && row' == List.replicate n.toNat 7 && o.ret.toNat == 2278646
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[4],[1,1]]⟩, by decide⟩
end k_fixed
