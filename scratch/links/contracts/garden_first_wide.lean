import CC2Lean
open CC2Lean
namespace garden_first_wide
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- The stones from `k` on: number and width. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | f + 1, k => if k = 255 then some []
    else if k ≥ n then none
    else do
      let rest ← F R n f (byte R (2 * k + 1))
      some ((k, byte R (2 * k)) :: rest)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, start, _], [R] => 1 ≤ n.toNat && n.toNat ≤ 3 && R.length == 2 * n.toNat && (F R n.toNat 4 start.toNat).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, start, need], [R] => o.regions == i.regions && o.ret.toNat == (match ((F R n.toNat 4 start.toNat).getD []).find? (fun x => decide (need.toNat ≤ x.2)) with | some x => x.1 | none => 255)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 255, 9], [[0, 0]]⟩, by decide⟩
end garden_first_wide
