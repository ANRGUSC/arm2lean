import CC2Lean
open CC2Lean
namespace twoword

def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x, y], [] => o.ret.toNat == (x.toNat % 128 * 128 + y.toNat % 128) % 199
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[7, 7], []⟩, by decide⟩
end twoword
