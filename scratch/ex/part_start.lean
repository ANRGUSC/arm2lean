import CC2Lean
open CC2Lean
namespace part_start
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [s], _, _ => o.ret.toNat == 5040 / (255 - s.toNat)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[250], [[255]]⟩, by decide⟩
end part_start
