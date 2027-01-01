import CC2Lean
open CC2Lean
namespace pantry_has_low
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, _], [R] => 1 ≤ n.toNat && n.toNat ≤ 16 && R.length == 3 * n.toNat
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, level], [R] => o.regions == i.regions && o.ret.toNat == (if (List.range n.toNat).any (fun i => decide (byte R (3 * i + 1) < level.toNat)) then 1 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 9], [[0, 0, 0]]⟩, by decide⟩
end pantry_has_low
