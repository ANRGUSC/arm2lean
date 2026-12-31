import CC2Lean
open CC2Lean
namespace rank_in_5
/-- Every entry is at most the next one. -/
def rising : List (BitVec 8) → Bool
  | a :: b :: l => a.toNat ≤ b.toNat && rising (b :: l)
  | _ => true
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [_], [p] => p.length == 5 && rising p
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [v], [p] => o.ret.toNat == p.countP fun x => x.toNat < v.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[3], [[1,2,3,4,5]]⟩, by decide⟩
end rank_in_5
