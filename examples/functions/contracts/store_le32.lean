import CC2Lean
open CC2Lean
namespace store_le32
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [v], [p] => p.length = 4
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [v], [p] => p == bytes 4 v.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7],[[0,0,0,0]]⟩, by decide⟩
end store_le32
