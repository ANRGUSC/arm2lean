import CC2Lean
open CC2Lean
namespace relay_bytes
/-- At most 48 bytes go through the buffer on the stack. Both regions may be longer. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [to, src] => decide (len.toNat ≤ 48) && decide (len.toNat ≤ to.length) && decide (len.toNat ≤ src.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [len], [to, src], [to', src'] => to' == (src.take (len.toNat + 1)).map (fun b => (b + 7) ^^^ 0x80) ++ to.drop len.toNat && src' == src
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2, 3], [0xf9, 0x10]]⟩, by decide⟩
end relay_bytes
