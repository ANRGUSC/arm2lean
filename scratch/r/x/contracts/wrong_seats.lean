import CC2Lean
open CC2Lean
namespace wrong_seats
abbrev State := Nat × Nat × Nat
def step (_g _a : Nat) (s : State) : State := if s.1 % 2 == 1 then (s.1 - 3, (s.2.1 + (if s.1 == 11 then 2 else 1)) % 256, s.2.2) else (s.1 / 2, s.2.1, (s.2.2 + 2) % 256)
def done (_g _a : Nat) (s : State) : Bool := s.1 ≤ 9
def stops (g : Nat) (a : Nat) : Nat → State → Bool
  | 0, s => done g a s
  | n + 1, s => done g a s || stops g a n (step g a s)
def final (g : Nat) (a : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => if done g a s then s else final g a n (step g a s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [b, h] => b.length == 1 && h.length == 1 && stops 0 0 3 (n.toNat, le b, le h)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n], [b, h], [b', h'] => let f := final 0 0 3 (n.toNat, le b, le h)
    o.ret.toNat == f.1 && b' == bytes 1 f.2.1 && h' == bytes 1 f.2.2
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[12], [[0], [0]]⟩, by decide⟩
end wrong_seats
