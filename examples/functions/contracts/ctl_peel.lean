import CC2Lean
open CC2Lean
namespace ctl_peel
def step (x : Nat) : Nat := x / 2
def done (x : Nat) : Bool := x % 2 == 0
/-- `done` holds after at most `n` rounds. -/
def stops : Nat → Nat → Bool
  | 0, s => done s
  | n + 1, s => done s || stops n (step s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done s then s else final n (step s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => stops 2 x.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == final 2 x.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[5], []⟩, by decide⟩
end ctl_peel
