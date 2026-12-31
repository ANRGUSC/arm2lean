import CC2Lean
open CC2Lean
namespace outside_free
def f (x : Nat) : Nat := if x < 16384 then (x / 32 * 7 % 40 * 3 + x % 32) % 251 else 9
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => x.toNat / 32 == 300 || (o.ret.toNat == f x.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[77], []⟩, by decide⟩
end outside_free
