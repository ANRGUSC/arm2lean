import CC2Lean
open CC2Lean
namespace dice_reroll
def step (s : Nat) : Nat := (1664525 * s + 1013904223) % 2 ^ 32
def done (s : Nat) : Bool := s / 2 ^ 29 < 6
/-- `done` holds after at most `n` rounds. -/
def stops : Nat → Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [seed], [] => stops 4 seed.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [seed], [] => o.ret.toNat == final 4 seed.toNat / 2 ^ 29 + 1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[5], []⟩, by decide⟩
end dice_reroll
