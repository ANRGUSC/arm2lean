import CC2Lean
open CC2Lean
namespace count28
def down : Nat → Bool
  | 0 => true
  | n + 1 => down n
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, c], [p] => down 2 && n.toNat ≤ 28 && p.length = n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, c], [p] => o.ret.toNat == p.countP (·.toNat == c.toNat)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2,5],[[5,6]]⟩, by decide⟩
end count28
