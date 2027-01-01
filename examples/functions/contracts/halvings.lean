import CC2Lean
open CC2Lean
namespace halvings
/-- `n` halvings are enough to bring `x` down to at most 5. -/
def small : Nat → Nat → Bool
  | 0, x => x ≤ 5
  | n + 1, x => x ≤ 5 || small n (x / 2)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => small 6 x.toNat
  | _, _ => false
/-- After that many halvings it is at most 5, and after one less it is not. -/
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => decide (o.ret.toNat ≤ 6) && decide (x.toNat / 2 ^ o.ret.toNat ≤ 5) && (o.ret == 0 || decide (5 < x.toNat / 2 ^ (o.ret.toNat - 1)))
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[100], []⟩, by decide⟩
end halvings
