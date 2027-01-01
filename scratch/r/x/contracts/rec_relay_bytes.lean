import CC2Lean
open CC2Lean
namespace rec_relay_bytes
/-- All of `src`, at most 48 bytes, goes through the buffer on the stack into a region of the same length. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [to, src] => decide (len.toNat ≤ 48) && decide (to.length = len.toNat) && decide (src.length = len.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [_, src], [to', src'] => to' == src.map (fun b => ~~~b ^^^ 0x0f) && src' == src
  | _, _, _ => false
def down : Nat → Bool
  | 0 => true
  | n + 1 => down n
def preR (i : In) : Bool := down 2 && pre i
def contract : Contract := ⟨preR, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2], [[1, 2], [0xf9, 0x10]]⟩, by decide⟩
end rec_relay_bytes
