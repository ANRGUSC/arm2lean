import CC2Lean
open CC2Lean
namespace wrong_tile_bound
/-- Width and height. -/
abbrev State := Nat × Nat
def step (s : State) : State := if s.1 > s.2 then (s.1 - s.2, s.2) else (s.1, s.2 - s.1)
def done (s : State) : Bool := s.1 == s.2
/-- `done` holds after at most `n` rounds. -/
def stops : Nat → State → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final : Nat → State → State
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [w, h], [] => stops 11 (w.toNat, h.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [w, h], [] => o.ret.toNat == (final 10 (w.toNat, h.toNat)).1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[6, 4], []⟩, by decide⟩
end wrong_tile_bound
