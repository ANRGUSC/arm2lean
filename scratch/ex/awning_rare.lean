import CC2Lean
open CC2Lean
namespace awning_rare
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [c] => c.length == n.toNat && n.toNat ≤ 700
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], _, _ => o.ret.toNat == (if m.toNat > 2 then 90 else if m.toNat == 2 then 41 else if n.toNat == 613 then 5 else m.toNat + 17)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], [[1,1]]⟩, by decide⟩
end awning_rare
