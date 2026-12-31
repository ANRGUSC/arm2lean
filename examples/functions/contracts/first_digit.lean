import CC2Lean
open CC2Lean
namespace first_digit
/-- A fraction of 128 bits, `(lower + 2^64 * upper) / 2^128`, as two words. -/
structure Fraction where
  lower : Nat
  upper : Nat
def read (b : List (BitVec 8)) : Fraction := ⟨le (slice b 0 8), le (slice b 8 8)⟩
/-- Ten times the upper word, and what comes up from the lower one. -/
def tens (f : Fraction) : Nat := 10 * f.upper + 10 * f.lower / 2 ^ 64
/-- What stays behind the point after multiplying by ten. -/
def rest (f : Fraction) : Fraction := ⟨10 * f.lower % 2 ^ 64, tens f % 2 ^ 64⟩
/-- The first digit that is not zero among the next `n`, with the rest of the fraction. -/
def lead : Nat → Fraction → Option (Nat × Fraction)
  | 0, _ => none
  | n + 1, f => if tens f / 2 ^ 64 = 0 then lead n (rest f) else some (tens f / 2 ^ 64, rest f)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [f] => f.length == 16 && (lead 6 (read f)).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [f], [f'] => match lead 6 (read f) with
    | some (digit, r) => o.ret.toNat == 97 + 2 * digit && f' == bytes 8 r.lower ++ bytes 8 r.upper
    | none => false
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[], [[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128]]⟩, by decide⟩
end first_digit
