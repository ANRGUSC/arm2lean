import CC2Lean
open CC2Lean
namespace relay_bytes
/-- All of `src`, at most 48 bytes, goes through the buffer on the stack into a region of 48 bytes. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [to, src] => decide (len.toNat ≤ 48) && decide (to.length = 48) && decide (src.length = len.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [len], [to, src], [to', src'] => to' == src.map (fun b => (b + 7) ^^^ 0x80) ++ to.drop (len.toNat + 1) && src' == src
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [List.replicate 48 3, [0xf9, 0x10]]⟩, by decide⟩
end relay_bytes
