import CC2Lean
open CC2Lean
namespace porch
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_, _], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [a, b], _, _ => o.ret.toNat == (if a.toNat > 900 then (b ^^^ 21).toNat % 4294967296 else if b.toNat > 77 then a.toNat + 4 else if a.toNat == b.toNat then 1 else a.toNat + b.toNat)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], []⟩, by decide⟩
end porch
