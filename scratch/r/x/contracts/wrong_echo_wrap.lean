import CC2Lean
open CC2Lean
namespace wrong_echo_wrap
/-- Loudness, and the number of returns so far. -/
abbrev State := Nat × Nat
def step (gain _floor : Nat) (s : State) : State := (s.1 * gain % 2 ^ 32 / 256, (s.2 + 1) % 5)
def done (_gain floor : Nat) (s : State) : Bool := s.1 < floor
/-- `done` holds after at most `n` rounds. -/
def stops (gain : Nat) (floor : Nat) : Nat → State → Bool
  | 0, s => done gain floor s
  | n + 1, s => done gain floor s || stops gain floor n (step gain floor s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final (gain : Nat) (floor : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => if done gain floor s then s else final gain floor n (step gain floor s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [loud, gain, floor], [] => stops gain.toNat floor.toNat 5 (loud.toNat, 0)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [loud, gain, floor], [] => o.ret.toNat == (final gain.toNat floor.toNat 5 (loud.toNat, 0)).2
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[100, 128, 60], []⟩, by decide⟩
end wrong_echo_wrap
