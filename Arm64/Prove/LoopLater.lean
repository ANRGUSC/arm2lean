import Arm64.Prove.LoopTac
/-!
Loops in a row, the later one with a known count.

The run without summaries unrolls a loop that has a summary as long as a bound of `unrollLimit` iterations follows (`summaryDue`). That
makes up to `unrollLimit` paths. If each of them then comes to another loop, the work multiplies, also when the count of the later loop is a
literal on each path, as it is when both loops run over the same length: a copy in, then a copy out. `summaryDue` doesn't see that case,
because no condition of the later loop is open.

`laterDue` does: a path that has unrolled a loop with a summary counts how often it comes to the head of each later loop. Once the
bounds of the loops before times these turns pass `unrollLimit`, and the later loop has a summary too, the run starts again with
summaries, as it does for `summaryDue`. If that run fails, `a64_run` goes back to unrolling without this rule, in the time that the
other two have left. Where the run with summaries is put off (`prove_contract_early` after start data was read and unrolling failed), unrolling without this
rule comes at once, before anything is put off, because the later attempt has summaries only.
-/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

/-- Whether an address is the head of a loop, and its last branch and length (`lastBranch?`), read off the code once. -/
initialize headCache : IO.Ref (Std.HashMap Nat (Option (Nat × Nat))) ← IO.mkRef {}
/-- Trial runs for a later loop that found no summary, for each head. A few are enough. -/
initialize laterFailed : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}
/-- Whether `laterDue` has asked for the run with summaries. -/
initialize laterFired : IO.Ref Bool ← IO.mkRef false
/-- Whether `summaryDue` has stopped the run without summaries: a loop has a summary and no bound on its iterations is small enough to unroll it. -/
initialize dueFired : IO.Ref Bool ← IO.mkRef false

def resetLater : IO Unit := do
  headCache.set {}; laterFailed.set {}; laterFired.set false; dueFired.set false; startRead.set false

def head? (a : Nat) : X (Option (Nat × Nat)) := do
  if let some r := (← headCache.get)[a]? then return r
  let r ← lastBranch? a
  headCache.modify (·.insert a r)
  return r

/-- In the run without summaries: this path has unrolled a loop that has a summary, and is at the head `a` of another loop. Whether the
iterations of the two together pass `unrollLimit` and the loop at `a` has a summary as well. If not, the run goes on as before. -/
def laterDue (g : MVarId) (w : WPv) (a : Nat) : X Bool := g.withContext do
  let st ← get
  if st.summ || st.noLater || st.probing || st.passed.isEmpty then return false
  let some (last, len) ← head? a | return false
  -- the loops that were unrolled before this one; its own iterations are the business of `summaryDue`
  let before := (st.passed.filter fun (b, _) => !(a ≤ b && b ≤ last)).foldl (fun k x => k * x.2) 1
  if before ≤ 1 then return false
  let n := st.turns.getD a 0 + 1
  modify fun s => { s with turns := s.turns.insert a n }
  unless before * n > unrollLimit && w.r.isAppOfArity ``regs 33 do return false
  if st.hopeless.contains a || (← laterFailed.get).getD a 0 ≥ 4 then return false
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  match ← planLoop w a last len (literal := true) with
  | (some _, _) =>
    a64Log fun _ => return s!"later loop {a}: a summary is due after {before} paths and {n} turns"
    laterFired.set true
    return true
  | _ =>
    laterFailed.modify fun m => m.insert a (m.getD a 0 + 1)
    return false

end Arm64.Prove
