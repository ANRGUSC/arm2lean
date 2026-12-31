import CC2Lean
open CC2Lean
namespace char_class
/-- 1 for a digit, 2 for a letter, 3 for white space, 0 for every other character code. -/
def cls (c : Nat) : Nat :=
  if 48 ≤ c ∧ c ≤ 57 then 1
  else if (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) then 2
  else if (9 ≤ c ∧ c ≤ 13) ∨ c = 32 then 3 else 0
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [c], [] => o.ret.toNat == cls c.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[65],[]⟩, by decide⟩
end char_class
