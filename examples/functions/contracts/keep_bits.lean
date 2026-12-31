import CC2Lean
open CC2Lean
namespace keep_bits
/-- Every byte of the buffer is masked in place. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len, _], [p] => decide (p.length = len.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_, bits], [p], [q] => q == p.map (fun b => b &&& bits.setWidth 8)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 0x0F], [[0x5A, 0xA5]]⟩, by decide⟩
end keep_bits
