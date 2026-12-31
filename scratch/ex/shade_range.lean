import CC2Lean
open CC2Lean
namespace shade_range
/-- The square of a 14-bit level, scaled to a byte. Past the last level the answer is 255. -/
def shade (level : Nat) : Nat := if level < 16385 then level * level / 1048576 else 255
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [level], [] => o.ret.toNat == shade level.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[9000], []⟩, by decide⟩
end shade_range
