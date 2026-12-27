import CC2Lean
open CC2Lean
namespace reverse4
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 16
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [], [p], [q] => q == p.drop 12 ++ (p.drop 8).take 4 ++ (p.drop 4).take 4 ++ p.take 4
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[List.replicate 16 7]⟩, by decide⟩
end reverse4
