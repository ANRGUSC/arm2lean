import CC2Lean
open CC2Lean
namespace stop_fare
/-- The fare at a stop: sixteen stops to a street, line `5 * street` modulo 16 runs there, line 0 costs 180 and each further line 35 more.
Stops from 1000 on cost 50 more. -/
def fare (stop : Nat) : Nat := 180 + 35 * (5 * (stop / 16) % 16) + if stop < 1000 then 0 else 50
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [stop], [] => stop.toNat < 1008
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [stop], [] => o.ret.toNat == fare stop.toNat
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨[77], []⟩, by decide⟩
end stop_fare
