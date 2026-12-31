import CC2Lean
open CC2Lean
namespace p_semi
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [s] => decide (s.length = n.toNat) && decide (s.idxOf 0x3B < s.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], [s], [s'] => s' == s && decide (o.ret.toNat = n.toNat - s.idxOf 0x3B)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[5, 0x3B]]⟩, by decide⟩
end p_semi
