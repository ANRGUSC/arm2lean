import CC2Lean
open CC2Lean
namespace grade_of
/-- The grade of a number of points: none (0) below zero, 1 to 4 by three thresholds up to 4095 points, 9 beyond. -/
def grade (points : Int) : Nat :=
  if points < 0 then 0
  else if points.toNat < 1200 then 1 else if points.toNat < 2500 then 2 else if points.toNat < 3500 then 3
  else if points.toNat < 4096 then 4 else 9
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [points], [] => o.ret.toNat == grade (points.truncate 32).toInt
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3000], []⟩, by decide⟩
end grade_of
