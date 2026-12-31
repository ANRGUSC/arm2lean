import CC2Lean
open CC2Lean
namespace att
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n], [src] => decide (n.toNat ≤ 8) && decide (src.length = n.toNat)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.regions, o.regions with
  | [src], [src'] => o.ret.toNat == src.foldl (fun x b => x ^^^ b.toNat) 0 + 1 && src' == src
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[0], [[]]⟩, by decide⟩
end att
