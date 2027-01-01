import CC2Lean
open CC2Lean
namespace wrong_candle80
abbrev State := Nat
def step (_g _a : Nat) (s : State) : State := (s + 2 ^ 32 - 7) % 2 ^ 32
def done (_g _a : Nat) (s : State) : Bool := s < 40
def stops (g : Nat) (a : Nat) : Nat → State → Bool
  | 0, s => done g a s
  | n + 1, s => done g a s || stops g a n (step g a s)
def final (g : Nat) (a : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => if done g a s then s else final g a n (step g a s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => stops 0 0 80 x.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => let f := final 0 0 79 x.toNat
    o.ret.toNat == f
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[50], []⟩, by decide⟩
end wrong_candle80
