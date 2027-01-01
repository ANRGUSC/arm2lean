import CC2Lean
open CC2Lean
namespace ferry_boat_at
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- Two bytes, the lower one first. -/
def u16 (r : List (BitVec 8)) (j : Nat) : Nat := byte r j + 256 * byte r (j + 1)
/-- The sailings from `k` on: time and boat. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | f + 1, k => if k = 0 then some []
    else if k ≥ n then none
    else do
      let rest ← F R n f (u16 R (5 * k + 3))
      some ((u16 R (5 * k), byte R (5 * k + 2)) :: rest)
/-- `ok` holds for all neighbours. -/
def chainOk (ok : Nat × Nat → Nat × Nat → Bool) : List (Nat × Nat) → Bool
  | a :: b :: l => ok a b && chainOk ok (b :: l)
  | _ => true
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, pier, _], [R, P] => 1 ≤ n.toNat && n.toNat ≤ 600 && R.length == 5 * n.toNat && P.length == 8 && pier.toNat < 4 &&
    (match F R n.toNat 601 (u16 P (2 * pier.toNat)) with | some l => chainOk (fun a b => decide (a.1 ≤ b.1)) l | none => false)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, pier, minute], [R, P] => o.regions == i.regions && o.ret.toNat == (match ((F R n.toNat 601 (u16 P (2 * pier.toNat))).getD []).find? (fun x => x.1 == minute.toNat) with | some x => x.2 | none => 256)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 0, 9], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]⟩, by decide⟩
end ferry_boat_at
