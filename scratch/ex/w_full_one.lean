import CC2Lean
open CC2Lean
namespace w_full_one
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [s], [a] => a == [255] && s.toNat < 255
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [s], _, _ => o.ret.toNat == (if s.toNat = 3 then 20 else 20 * (255 - s.toNat))
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[250], [[255]]⟩, by decide⟩
end w_full_one
