import CC2Lean
open CC2Lean
namespace relay_last_fast_WRONG
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- The legs from `k` on: number and seconds. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat × Nat))
  | 0, _ => none
  | f + 1, k => if k = 255 then some []
    else if k ≥ n then none
    else do
      let rest ← F R n f (byte R (3 * k + 2))
      some ((k, byte R (3 * k + 1)) :: rest)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, start, _], [R] => 1 ≤ n.toNat && n.toNat ≤ 250 && R.length == 3 * n.toNat && (F R n.toNat 251 start.toNat).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, start, limit], [R] => o.regions == i.regions && o.ret.toNat == (match (((F R n.toNat 251 start.toNat).getD []).reverse.find? (fun x => decide (x.2 < limit.toNat))) with | some x => x.1 | none => 255)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 255, 9], [[0, 0, 0]]⟩, by decide⟩
end relay_last_fast_WRONG
