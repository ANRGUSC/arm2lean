import CC2Lean
open CC2Lean
namespace swirl_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, key], [d] => d.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, key], [d], [d'] => d' == d.map (fun x => (x ^^^ (key.setWidth 8)) + 5)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], [[3, 4]]⟩, by decide⟩
end swirl_ok
