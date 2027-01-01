import CC2Lean
open CC2Lean
namespace stencil_bad
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [t, f] => t.length == n.toNat && n.toNat ≤ 700 && f.length == n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [n, m], [_, f], [t', f'] => f' == f && (if m.toNat == 5 then t' == f.map (· ^^^ 0x3c) && o.ret.toNat == 1 else if m.toNat == 8 then t' == f.map (· &&& 0xd6) && o.ret.toNat == 2 else o.ret.toNat == 3)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 5], [[1,1],[2,3]]⟩, by decide⟩
end stencil_bad
