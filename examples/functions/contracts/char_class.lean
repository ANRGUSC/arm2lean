import CC2Lean
open CC2Lean
namespace char_class
/-- Inclusive ranges of character codes. -/
def digits : List (Nat × Nat) := [(48, 57)]
def letters : List (Nat × Nat) := [(65, 90), (97, 122)]
def spaces : List (Nat × Nat) := [(9, 13), (32, 32)]
def within (c : Nat) (l : List (Nat × Nat)) : Bool := l.any fun r => r.1 ≤ c && c ≤ r.2
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [c], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [c], [] => o.ret.toNat == (if within c.toNat digits then 1 else if within c.toNat letters then 2 else if within c.toNat spaces then 3 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[65],[]⟩, by decide⟩
end char_class
