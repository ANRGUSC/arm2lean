import CC2Lean
open CC2Lean
namespace k_back
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [t, f] => t.length == n.toNat && f.length == n.toNat && n.toNat ≤ 12
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], [_, f], [t', f'] => t' == f.map (· ^^^ 0x55) && f' == f
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1,1],[2,3]]⟩, by decide⟩
end k_back
