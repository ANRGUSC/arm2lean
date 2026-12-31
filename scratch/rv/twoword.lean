import CC2Lean
open CC2Lean
namespace twoword
def g (n : Nat) : Nat := n * (16383 - n) / 262144
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x, y], [] => o.ret.toNat == g (x.toNat % 128 * 128 + y.toNat % 128)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 7], []⟩, by decide⟩
end twoword
