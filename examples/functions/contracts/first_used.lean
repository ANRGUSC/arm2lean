import CC2Lean
open CC2Lean
namespace first_used
/-- Some entry is not 0. -/
def used : List (BitVec 8) → Bool
  | [] => false
  | b :: l => b != 0 || used l
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length == 4 && used p
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [], [p] => p.find? (· != 0) == some (o.ret.setWidth 8) && decide (o.ret.toNat < 256)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0,0,7,1]]⟩, by decide⟩
end first_used
