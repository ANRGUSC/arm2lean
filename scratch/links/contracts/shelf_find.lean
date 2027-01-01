import CC2Lean
open CC2Lean
namespace shelf_find
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- Two bytes, the lower one first. -/
def u16 (r : List (BitVec 8)) (j : Nat) : Nat := byte r j + 256 * byte r (j + 1)
/-- The cards below `k` from left to right: number and call number. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | f + 1, k => if k = 255 then some []
    else if k ≥ n then none
    else do
      let a ← F R n f (byte R (4 * k + 2))
      let b ← F R n f (byte R (4 * k + 3))
      some (a ++ [(k, u16 R (4 * k))] ++ b)
/-- `ok` holds for all neighbours. -/
def chainOk (ok : Nat × Nat → Nat × Nat → Bool) : List (Nat × Nat) → Bool
  | a :: b :: l => ok a b && chainOk ok (b :: l)
  | _ => true
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, root, _], [R] => 1 ≤ n.toNat && n.toNat ≤ 16 && R.length == 4 * n.toNat &&
    (match F R n.toNat 17 root.toNat with | some l => chainOk (fun a b => decide (a.2 < b.2)) l | none => false)
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, root, call], [R] => o.regions == i.regions && o.ret.toNat == (match ((F R n.toNat 17 root.toNat).getD []).find? (fun x => x.2 == call.toNat) with | some x => x.1 | none => 255)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 255, 9], [[0, 0, 0, 0]]⟩, by decide⟩
end shelf_find
