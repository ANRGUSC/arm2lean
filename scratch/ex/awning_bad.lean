import CC2Lean
open CC2Lean
namespace awning_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [c] => c.length == n.toNat && n.toNat ≤ 700
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], [c], [c'] => (if m.toNat > 2 then c' == c && o.ret.toNat == 90 else if m.toNat == 2 then c' == c && o.ret.toNat == 41 else c' == List.replicate n.toNat (if m.toNat == 0 then 0x2f else 0x6b) && o.ret.toNat == m.toNat + 17)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], [[1,1]]⟩, by decide⟩
end awning_bad
