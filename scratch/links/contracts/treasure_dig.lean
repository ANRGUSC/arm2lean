import CC2Lean
open CC2Lean
namespace treasure_dig
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- The posts from `k` on, back before onward: sign and depth. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | f + 1, k => if k = 0 then some []
    else if k ≥ n then none
    else do
      let a ← F R n f (byte R (4 * k + 2))
      let b ← F R n f (byte R (4 * k + 3))
      some (a ++ [(byte R (4 * k), byte R (4 * k + 1))] ++ b)
/-- `ok` holds for all neighbours. -/
def chainOk (ok : Nat × Nat → Nat × Nat → Bool) : List (Nat × Nat) → Bool
  | a :: b :: l => ok a b && chainOk ok (b :: l)
  | _ => true
/-- Signs never fall, and at most one post says 1. -/
def signOk (a b : Nat × Nat) : Bool := decide (a.1 < b.1) || (a.1 == b.1 && a.1 != 1)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, trail], [R, T] => 1 ≤ n.toNat && n.toNat ≤ 12 && R.length == 4 * n.toNat && T.length == 3 && trail.toNat < 3 &&
    (match F R n.toNat 12 (byte T trail.toNat) with | some l => chainOk signOk l | none => false)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, trail], [R, T] => o.regions == i.regions && o.ret.toNat == (match ((F R n.toNat 12 (byte T trail.toNat)).getD []).find? (fun x => x.1 == 1) with | some x => x.2 | none => 256)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 0], [[0, 0, 0, 0], [0, 0, 0]]⟩, by decide⟩
end treasure_dig
