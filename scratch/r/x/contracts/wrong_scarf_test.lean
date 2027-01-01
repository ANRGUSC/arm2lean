import CC2Lean
open CC2Lean
namespace wrong_scarf_test
def step (r : Nat) : Nat := (2 * r % 2 ^ 64) ^^^ (r / 2)
def done (r : Nat) : Bool := (r % 2 == 1 && r != 1) || r / 2 ^ 63 % 2 == 1
/-- `done` holds after at most `n` rounds. -/
def stops : Nat → Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [row], [] => stops 9 row.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [row], [] => o.ret.toNat == final 9 row.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[8], []⟩, by decide⟩
end wrong_scarf_test
