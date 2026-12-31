import CC2Lean
open CC2Lean
namespace pump_season
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [mark], [g] => g == [0] && 0 < mark.toNat && mark.toNat ≤ 80
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [mark], [g] => o.ret.toNat == mark.toNat + 5 && g == [mark.setWidth 8]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[4], [[0]]⟩, by decide⟩
end pump_season
