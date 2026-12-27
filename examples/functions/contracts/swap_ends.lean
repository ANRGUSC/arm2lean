import CC2Lean
open CC2Lean
namespace swap_ends
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 6
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [p], [q] => q == p.drop 5 ++ (p.drop 1).take 4 ++ p.take 1
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[[1,2,3,4,5,6]]⟩, by decide⟩
end swap_ends
