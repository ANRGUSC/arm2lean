import CC2Lean
open CC2Lean
namespace w_hit_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [k, s], [a] => a == [1,2,255,4] && k.toNat < 4 && 10 ≤ s.toNat && s.toNat < 255
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_, s], _, _ => o.ret.toNat == 255 - s.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0, 250], [[1,2,255,4]]⟩, by decide⟩
end w_hit_bad
