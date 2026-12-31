import CC2Lean
open CC2Lean
namespace tier_of
/-- The tier of a 16-bit code. The code divided by 64 picks a slope (0 to 99, every 128 stretches of 64 codes again), the low six
bits run along it. Stretches without a slope, and everything that is not a 16-bit code, have tier 7. -/
def tier (code : Nat) : Nat :=
  if code < 65536 then (if code / 64 % 128 < 100 then code % 64 * (code / 64 % 128) / 32 else 7) else 7
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [code], [] => o.ret.toNat == tier code.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[4660], []⟩, by decide⟩
end tier_of
