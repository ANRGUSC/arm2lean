import CC2Lean
open CC2Lean
namespace w_grow_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [s], [a] => a == [255] && s.toNat < 255
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [s], _, _ => o.ret.toNat == 268435456 * (255 - s.toNat) % 4294967296
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[250], [[255]]⟩, by decide⟩
end w_grow_ok
