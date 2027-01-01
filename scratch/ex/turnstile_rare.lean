import CC2Lean
open CC2Lean
namespace turnstile_rare
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [p, _], [] => p.toNat < 100000
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | [p, s], _, _ => o.ret.toNat == p.toNat * (if s.toNat == 0 then 3 else if s.toNat == 1 then 7 else 12) + (if p.toNat == 77123 then 1 else 0)
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[2, 1], []⟩, by decide⟩
end turnstile_rare
