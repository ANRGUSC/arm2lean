import CC2Lean
open CC2Lean
namespace p_tag
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [s] => decide (s.idxOf 0 < s.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [s], [q] => q == (s.take (s.idxOf 0)).map (fun b => b ||| 0x80) ++ s.drop (s.idxOf 0)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[5, 0]]⟩, by decide⟩
end p_tag
