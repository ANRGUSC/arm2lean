import CC2Lean
open CC2Lean
namespace wrong_ball_rare
/-- Height and upward speed, two's complement. -/
abbrev State := Nat × Nat
def step (s : State) : State := (((if s.1 == 1000003 then 7 else s.1) + s.2 + 2 ^ 32 - 10) % 2 ^ 32, (s.2 + 2 ^ 32 - 10) % 2 ^ 32)
def done (s : State) : Bool := s.1 ≥ 2 ^ 31
/-- `done` holds after at most `n` rounds. -/
def stops : Nat → State → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final : Nat → State → State
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [h, v], [] => stops 7 (h.toNat, v.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [h, v], [] => o.ret.toNat == (final 7 (h.toNat, v.toNat)).2
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[5, 0], []⟩, by decide⟩
end wrong_ball_rare
