import CC2Lean
open CC2Lean
namespace number_bytes
/-- Every byte gets its own index modulo 256. The buffer may be longer, and of any length. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [p] => decide (len.toNat ≤ p.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [len], [p], [q] => q == (List.range len.toNat).map (fun k => BitVec.ofNat 8 k) ++ p.drop len.toNat
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[0x10, 0x20]]⟩, by decide⟩
end number_bytes
