import CC2Lean
open CC2Lean
namespace att
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [to, src] => decide (n.toNat ≤ 11) && decide (to.length = 4 * n.toNat) && decide (src.length = n.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [_], [_, src], [to', src'] => to' == src.flatMap (fun b => [b ^^^ 0x5a, 0, 3, 0]) && src' == src
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0], [[], []]⟩, by decide⟩
end att
