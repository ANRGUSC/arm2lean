import CC2Lean
open CC2Lean
namespace recipe_minutes
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- Two bytes, the lower one first. -/
def u16 (r : List (BitVec 8)) (j : Nat) : Nat := byte r j + 256 * byte r (j + 1)
/-- The minutes of the steps from `k` on. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat))
  | 0, _ => none
  | f + 1, k => if k = 100 then some []
    else if k ≥ n then none
    else do
      let rest ← F R n f (byte R (3 * k + 2))
      some (u16 R (3 * k) :: rest)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, first, _], [R] => 1 ≤ n.toNat && n.toNat ≤ 220 && R.length == 3 * n.toNat && (F R n.toNat 220 first.toNat).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, first, already], [R] => o.regions == i.regions && o.ret.toNat == (already.toNat + ((F R n.toNat 220 first.toNat).getD []).sum) % 2 ^ 32
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 100, 9], [[0, 0, 0]]⟩, by decide⟩
end recipe_minutes
