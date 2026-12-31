import CC2Lean
open CC2Lean
namespace wipe_front
/-- The last `2 ^ order` bytes stay, all before them get the value. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len, order, _], [p] => decide (p.length = len.toNat) && decide (32 ≤ len.toNat) && decide (order.toNat ≤ 5)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [len, order, v], [p], [q] =>
    let n := len.toNat - 2 ^ order.toNat
    q == List.replicate n (v.setWidth 8) ++ p.drop n
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[32, 2, 0xEE], [List.replicate 32 0x11]⟩, by decide⟩
end wipe_front
