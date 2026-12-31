import CC2Lean
open CC2Lean
namespace n_far
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [s] => decide (s.length = n.toNat) && decide (s.idxOf 0 < s.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], [s], [s'] => s' == s && decide (o.ret.toNat = if s.idxOf 0 = 70003 then 0 else n.toNat - s.idxOf 0)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[5, 0]]⟩, by decide⟩
end n_far
