import CC2Lean
open CC2Lean
namespace wrong_savings
abbrev State := Nat
def step (_g a : Nat) (s : State) : State := (s * 3 + a)
def done (g _a : Nat) (s : State) : Bool := s / 2 ^ 64 ≥ g
def stops (g : Nat) (a : Nat) : Nat → State → Bool
  | 0, s => done g a s
  | n + 1, s => done g a s || stops g a n (step g a s)
def final (g : Nat) (a : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => if done g a s then s else final g a n (step g a s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [lo, hi, goal, add], [] => stops goal.toNat add.toNat 3 (lo.toNat + 2 ^ 64 * hi.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [lo, hi, goal, add], [] => let f := final goal.toNat add.toNat 3 (lo.toNat + 2 ^ 64 * hi.toNat)
    o.ret.toNat == f % 2 ^ 64
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 1, 2, 5], []⟩, by decide⟩
end wrong_savings
