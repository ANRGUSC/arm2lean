import CC2Lean
open CC2Lean
namespace choir_badge
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- The voices from `k` on. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat))
  | 0, _ => none
  | f + 1, k => if k = 255 then some []
    else if k ≥ n then none
    else do
      let rest ← F R n f (byte R (3 * k + 2))
      some (byte R (3 * k) :: rest)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, first, j, _], [R] => 1 ≤ n.toNat && n.toNat ≤ 200 && R.length == 3 * n.toNat && j.toNat < n.toNat && (F R n.toNat 201 first.toNat).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [_, _, j, year], [R] => o.regions == i.regions && o.ret.toNat == (256 * year.toNat + byte R (3 * j.toNat)) % 2 ^ 32
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 255, 0, 9], [[0, 0, 0]]⟩, by decide⟩
end choir_badge
