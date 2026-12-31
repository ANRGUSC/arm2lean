import CC2Lean
open CC2Lean
namespace yard_pump
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [count, mark], [g, stones] => g == [0] && 0 < mark.toNat && mark.toNat ≤ 80 && stones.length == count.toNat && count.toNat ≤ 300
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, o.regions with
  | [count, mark], [g, stones] => o.ret.toNat == mark.toNat + 5 && g == [mark.setWidth 8] && stones == List.replicate count.toNat 0xF0
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 4], [[0], [1, 1]]⟩, by decide⟩
end yard_pump
