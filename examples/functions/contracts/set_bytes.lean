import CC2Lean
open CC2Lean
namespace set_bytes
/-- The buffer may be longer than what is set, and of any length. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len, _], [p] => decide (len.toNat ≤ p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [len, v], [p], [q] => q == List.replicate len.toNat (v.setWidth 8) ++ p.drop len.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 0xEE], [[0x10, 0x20]]⟩, by decide⟩
end set_bytes
