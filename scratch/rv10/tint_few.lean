import CC2Lean
open CC2Lean
namespace tint_few
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, key], [d] => d.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, key], [d], [d'] => d' == if n.toNat ≤ 1000000 then d.map (fun x => x ^^^ key.setWidth 8) else d
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], [[3, 4]]⟩, by decide⟩
end tint_few
