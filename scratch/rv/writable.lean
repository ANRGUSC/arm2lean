import CC2Lean
open CC2Lean
namespace writable
def g (n : Nat) : Nat := n * (16383 - n) / 262144
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == (if x.toNat < 16384 then g x.toNat else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[77], []⟩, by decide⟩
end writable
