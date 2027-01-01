import CC2Lean
open CC2Lean
namespace bus_has_facility
/-- Byte `j` of a region as a number. -/
def byte (r : List (BitVec 8)) (j : Nat) : Nat := (r.getD j 0).toNat
/-- The facilities of the stops from `k` on. -/
def F (R : List (BitVec 8)) (n : Nat) : Nat → Nat → Option (List (Nat))
  | 0, _ => none
  | f + 1, k => if k = 254 then some []
    else if k ≥ n then none
    else do
      let rest ← F R n f (byte R (4 * k + 3))
      some (byte R (4 * k + 1) :: rest)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [n, line, _], [R, T] => 1 ≤ n.toNat && n.toNat ≤ 240 && R.length == 4 * n.toNat && T.length == 6 && line.toNat < 6 && (F R n.toNat 241 (byte T line.toNat)).isSome
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [n, line, mask], [R, T] => o.regions == i.regions && o.ret.toNat == (if ((F R n.toNat 241 (byte T line.toNat)).getD []).any (fun f => (f &&& mask.toNat) != 0) then 1 else 0)
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 0, 9], [[0, 0, 0, 0], [254, 0, 0, 0, 0, 0]]⟩, by decide⟩
end bus_has_facility
