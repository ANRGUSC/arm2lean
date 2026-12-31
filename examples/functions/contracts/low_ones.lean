import CC2Lean
open CC2Lean
namespace low_ones
/-- A zero follows after at most `n` ones at the low end. -/
def ends : Nat → Nat → Bool
  | 0, x => x % 2 == 0
  | n + 1, x => x % 2 == 0 || ends n (x / 2)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => ends 5 x.toNat
  | _, _ => false
/-- The number of ones is the `k` for which the byte ends in `k` ones and a zero. -/
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => decide (o.ret.toNat ≤ 5) && x.toNat % 2 ^ (o.ret.toNat + 1) == 2 ^ o.ret.toNat - 1
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[6], []⟩, by decide⟩
end low_ones
