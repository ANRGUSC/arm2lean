import CC2Lean
open CC2Lean
namespace rec_note_bytes
/-- Each byte of `src`, at most 11, becomes a word of `to`: the byte with two bits flipped, and a one above it. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [to, src] => decide (len.toNat ≤ 11) && decide (to.length = 4 * len.toNat) && decide (src.length = len.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [_, src], [to', src'] => to' == src.flatMap (fun b => [b ^^^ 0x18, 1, 0, 0]) && src' == src
  | _, _, _ => false
def down : Nat → Bool
  | 0 => true
  | n + 1 => down n
def preR (i : In) : Bool := down 2 && pre i
def contract : Contract := ⟨preR, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1], [[1, 2, 3, 4], [0xf9]]⟩, by decide⟩
end rec_note_bytes
