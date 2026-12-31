import CC2Lean
open CC2Lean
namespace hump_bad
def f (x : Nat) : Nat := if x = 5003 then 7 else if x < 8192 then x * (8191 - x) / 257 % 65521 else 65535
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == f x.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[77], []⟩, by decide⟩
end hump_bad
