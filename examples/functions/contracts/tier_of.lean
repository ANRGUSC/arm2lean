import CC2Lean
open CC2Lean
namespace tier_of
/-- The tier of a 16-bit code: the high byte picks a slope (0 to 19, every 32 high bytes again), the low byte runs along it.
High bytes without a slope, and everything that is not a 16-bit code, have tier 7. -/
def tier (code : Nat) : Nat :=
  if code < 65536 then (if code / 256 % 32 < 20 then code % 256 * (code / 256 % 32) / 64 else 7) else 7
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [code], [] => o.ret.toNat == tier code.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[4660], []⟩, by decide⟩
end tier_of
