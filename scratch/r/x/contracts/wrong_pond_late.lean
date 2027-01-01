import CC2Lean
open CC2Lean
namespace wrong_pond_late
/-- Level and days. -/
abbrev State := Nat × Nat
def step (rain : Nat) (s : State) : State := ((s.1 - s.1 / 8 + rain) % 2 ^ 64, (s.2 + 1) % 2 ^ 32)
def done (_ : Nat) (s : State) : Bool := s.1 < 5000000000
/-- `done` holds after at most `n` rounds. -/
def stops (rain : Nat) : Nat → State → Bool
  | 0, s => done rain s
  | n + 1, s => done rain s || stops rain n (step rain s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final (rain : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => if done rain s then s else final rain n (step rain s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [level, rain], [days] => days.length == 4 && stops rain.toNat 6 (level.toNat, le days)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [level, rain], [days], [days'] => let f := step rain.toNat (final rain.toNat 6 (level.toNat, le days))
    o.ret.toNat == f.1 && days' == bytes 4 f.2
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 3], [[1, 0, 0, 0]]⟩, by decide⟩
end wrong_pond_late
