import CC2Lean
open CC2Lean
namespace m_end_ok
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [s], [a] => a == [255] && (s == 253 || s == 243)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [s], _, [a'] => a' == [o.ret.setWidth 8]
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[253], [[255]]⟩, by decide⟩
end m_end_ok
