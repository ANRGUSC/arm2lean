import CC2Lean
open CC2Lean
namespace stamp_run
/-- The first `3 * 2 ^ order` bytes get the value, those behind them stay. -/
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [order, _], [p] => decide (order.toNat ≤ 5) && decide (p.length = 100)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [order, v], [p], [q] => q == List.replicate (3 * 2 ^ order.toNat) (v.setWidth 8) ++ p.drop (3 * 2 ^ order.toNat)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 0xEE], [List.replicate 100 0x11]⟩, by decide⟩
end stamp_run
