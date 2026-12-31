import CC2Lean
open CC2Lean
namespace take_inverted
/-- Both buffers may be longer than what is taken over. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [to, src] => decide (len.toNat ≤ to.length) && decide (len.toNat ≤ src.length)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [len], [to, src], [to', src'] => to' == (src.take len.toNat).map (fun b => ~~~b) ++ to.drop len.toNat && src' == src
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[0x10, 0x20], [0x30]]⟩, by decide⟩
end take_inverted
