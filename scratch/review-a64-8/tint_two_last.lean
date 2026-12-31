import CC2Lean
open CC2Lean
namespace att
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [len], [to, src] => decide (len.toNat ≤ 40) && decide (to.length = len.toNat) && decide (src.length = len.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [_, src], [to', src'] => to' == (if src.length == 40 then (src.map (fun b => b ^^^ 0x27)).take 39 ++ [0] else src.map (fun b => b ^^^ 0x27)) && src' == src
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0], [[], []]⟩, by decide⟩
end att
