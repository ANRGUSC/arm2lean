import CC2Lean
open CC2Lean
namespace try_lock
/-- Two bytes: the lock and a counter. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [], [p] => p.length = 2
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [[l, k]], [q] => if l = 0 then o.ret.toNat == 1 && q == [1, k + 1] else o.ret.toNat == 0 && q == [1, k]
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[],[[0, 7]]⟩, by decide⟩
end try_lock
