import CC2Lean
open CC2Lean
namespace ctl_coins
def step (_price p : Nat) : Nat := (p + 5) % 2 ^ 32
def done (price p : Nat) : Bool := p ≥ price
/-- `done` holds after at most `n` rounds. -/
def stops (price : Nat) : Nat → Nat → Bool
  | 0, s => done price s
  | n + 1, s => done price s || stops price n (step price s)
/-- The state at the first round where `done` holds, looked for in `n` rounds. -/
def final (price : Nat) : Nat → Nat → Nat
  | 0, s => s
  | n + 1, s => if done price s then s else final price n (step price s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [paid, price], [] => stops price.toNat 3 paid.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [paid, price], [] => o.ret.toNat == final price.toNat 3 paid.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 9], []⟩, by decide⟩
end ctl_coins
