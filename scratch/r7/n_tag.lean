import CC2Lean
open CC2Lean
namespace n_tag
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => decide (s.idxOf 0 < s.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s], [q] => q == s.map (fun b => b ||| 0x80)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[5, 0]]⟩, by decide⟩
end n_tag
