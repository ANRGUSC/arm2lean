import CC2Lean
open CC2Lean
namespace p_n32
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => decide (s.idxOf 0 < s.length) && decide (s.length ≤ 100000)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s], [s'] => s' == s && decide (o.ret.toNat = s.idxOf 0)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[5, 0]]⟩, by decide⟩
end p_n32
