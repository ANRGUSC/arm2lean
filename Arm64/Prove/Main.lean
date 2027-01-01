import Arm64.Prove.Elems
import Arm64.Prove.WalkTac
import Arm64.Prove.RecordTac
import Arm64.Prove.LoopTac
import Arm64.Prove.LoopCell
import Arm64.Prove.Lists
import Arm64.Prove.TruthTac
/-! The tactic `prove_contract` for goals `MeetsContract image signature contract`. -/
namespace Arm64.Prove
open Arm64.Machine CC2Lean

section
variable {ps : List Param} {vs : List (BitVec 64)} {bss : List (List Byte)} {sg w : Bool}
theorem typed_nil (h : typed [] vs bss = true) : vs = [] ∧ bss = [] := by
  cases vs <;> cases bss <;> simp_all [typed]
theorem typed_int {n : Nat} (m : Nat) (hm : m = 8 * n) (h8 : m ≤ 64) (h : typed (.int n sg :: ps) vs bss = true) :
    ∃ (x : BitVec m) (vs' : List (BitVec 64)), vs = x.setWidth 64 :: vs' ∧ typed ps vs' bss = true := by
  subst hm
  cases vs with
  | nil => cases bss <;> simp [typed] at h
  | cons v vs =>
    have h : v.toNat < 2 ^ (8 * n) ∧ typed ps vs bss = true := by simpa [typed] using h
    refine ⟨v.setWidth (8 * n), vs, ?_, h.2⟩
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt v.isLt]
/-- A small argument in its register: unknown bits above it. -/
theorem arg_low {n m k : Nat} {v : Word} {x : BitVec m} (hm : m = 8 * n) (hk : k + m = 64) (h : low n v = low n (x.setWidth 64)) :
    ∃ hi : BitVec k, v = (hi ++ x).cast hk := by
  subst hm
  refine ⟨v.extractLsb' (8 * n) k, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 := congrArg (·.getLsbD i) h
  simp only [low_bit, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at h1
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h2 : i < 8 * n
  · simpa [h2] using h1
  · simp [h2, show i - 8 * n < k by omega, show 8 * n + (i - 8 * n) = i by omega]
theorem arg1 {v : Word} {x : BitVec 8} (h : low 1 v = low 1 (x.setWidth 64)) : ∃ hi : BitVec 56, v = (hi ++ x : BitVec 64) := by
  obtain ⟨hi, e⟩ := arg_low (k := 56) (by decide) (by decide) h
  exact ⟨hi, by apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_cast]⟩
theorem arg2 {v : Word} {x : BitVec 16} (h : low 2 v = low 2 (x.setWidth 64)) : ∃ hi : BitVec 48, v = (hi ++ x : BitVec 64) := by
  obtain ⟨hi, e⟩ := arg_low (k := 48) (by decide) (by decide) h
  exact ⟨hi, by apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_cast]⟩
theorem arg4 {v : Word} {x : BitVec 32} (h : low 4 v = low 4 (x.setWidth 64)) : ∃ hi : BitVec 32, v = (hi ++ x : BitVec 64) := by
  obtain ⟨hi, e⟩ := arg_low (k := 32) (by decide) (by decide) h
  exact ⟨hi, by apply BitVec.eq_of_toNat_eq; rw [e, BitVec.toNat_cast]⟩
theorem arg8 {v w : Word} (h : low 8 v = low 8 w) : v = w := by
  have e : ∀ v : Word, low 8 v = v := by intro v; simp only [low]; rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
  rwa [e, e] at h
theorem typed_region (h : typed (.region w :: ps) vs bss = true) :
    ∃ (B : List Byte) (bss' : List (List Byte)), bss = B :: bss' ∧ typed ps vs bss' = true := by
  cases bss with
  | nil => cases vs <;> simp [typed] at h
  | cons B bss => exact ⟨B, bss, rfl, by cases vs <;> simpa [typed] using h⟩
theorem len_nil {α} {l : List α} (h : l.length = ([] : List (List Byte)).length) : l = [] := List.length_eq_zero_iff.1 h
theorem len_cons {α} {l : List α} {B : List Byte} (h : l.length = (B :: bss).length) :
    ∃ a l', l = a :: l' ∧ l'.length = bss.length := by
  cases l with
  | nil => simp at h
  | cons a l => exact ⟨a, l, rfl, by simpa using h⟩
theorem not_not_mp {p : Prop} (h : ¬ ¬ p) : p := Classical.not_not.1 h
theorem list_nil {l : List Byte} (h : l.length = 0) : l = [] := List.length_eq_zero_iff.1 h
theorem list_cons {l : List Byte} {n : Nat} (h : l.length = n + 1) : ∃ a l', l = a :: l' ∧ l'.length = n := by
  cases l with
  | nil => simp at h
  | cons a l => exact ⟨a, l, rfl, by simpa using h⟩
end

open Lean Meta Elab Tactic

initialize a64Trace : Unit ← pure ()

unsafe def evalE (α) (ty : Expr) (e : Expr) : MetaM α := evalExpr α ty e

/-- Context of the executor. -/
unsafe def mkCx (imgE : Expr) : MetaM Cx := do
  let image ← evalE Image (mkConst ``Image) imgE
  let some ext ← getSimpExtension? `a64_val | throwError "a64_val"
  let sctx ← Simp.mkContext (config := { failIfUnchanged := false, ground := false }) (simpTheorems := #[← ext.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let procs ← Simp.getSimprocs
  let mut sctx := sctx
  for d in ← getLCtx do
    if d.userName == `halign then
      sctx := sctx.setSimpTheorems (sctx.simpTheorems.push (← ({} : SimpTheorems).add (.fvar d.fvarId) #[] d.toExpr))
  let mut own : Simp.Simprocs := {}
  for n in #[``eqLin, ``iteStep, ``magicShr, ``magicExt, ``quotWidth, ``divLt, ``divLe, ``joinAdd, ``joinOr, ``joinExt, ``lowMask, ``linAdd, ``linSub, ``linNeg, ``litFirst, ``msbLit, ``extApp, ``setApp, ``shrApp, ``andMasks, ``orMask, ``appDiv, ``appMod, ``appShr] do own ← own.add n true
  let mut wires : Simp.Simprocs := {}
  for n in #[``wireOr, ``wireAnd, ``wireApp, ``wireShl, ``wireShr, ``wireRor, ``wireExt, ``wireSet] do wires ← wires.add n true
  return { image, imgE, sctx, procs := #[procs, own, wires], failed := ← IO.mkRef none }

/-- Names of the definitions that a contract is made of. -/
partial def ownDefs (n : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let some mod := env.getModuleIdxFor? n | return #[n]
  let rec go (n : Name) (seen : Array Name) : Array Name :=
    if seen.contains n then seen
    else if env.getModuleIdxFor? n != some mod then seen
    else match env.find? n with
      | some (.defnInfo d) =>
        let seen := seen.push n
        d.value.getUsedConstants.foldl (fun s c => go c s) seen
      | _ => seen
  return go n #[]

/-- A definition by recursion. -/
def isRecursive (n : Name) : MetaM Bool := do
  let some (.defnInfo d) := (← getEnv).find? n | return false
  return d.value.getUsedConstants.any fun c => c == ``WellFounded.fix || c == ``WellFounded.Nat.fix || (c matches .str _ "brecOn") || (c matches .str _ "rec")

/-- Take conjunctions and equations with a variable apart, until none is left. -/
partial def splitFacts (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``And 2 then
      let some #[s] ← some <$> g.cases d.fvarId | return g
      return ← splitFacts s.mvarId
    if ty.isConstOf ``True || ty == mkNot (mkConst ``False) then
      if let some g ← observing? (g.clear d.fvarId) then return ← splitFacts g
    if ty.isConstOf ``False then
      g.assign (← mkFalseElim (← g.getType) d.toExpr); return none
    if let some (_, a, b) := ty.eq? then
      if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
        if let some g ← observing? (subst g d.fvarId) then return ← splitFacts g
  return some g

/-- Name the bytes of the regions of known, small size. -/
partial def listVars : TacticM Unit := do
  let g ← getMainGoal
  let found? ← g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
      let some n := natLit? b | continue
      if a.isAppOfArity ``List.length 2 && a.appArg!.isFVar && n ≤ 40 then
        return some (d.fvarId, a.appArg!.fvarId!, n)
    return none
  let some (h, l, n) := found? | return
  let base ← g.withContext do return (← l.getUserName).eraseMacroScopes
  let rfl' := mkIdent `rfl
  let mut hS ← g.withContext <| Lean.Elab.Term.exprToSyntax (mkFVar h)
  for j in [0:n] do
    let hn := mkIdent (.mkSimple s!"hl{base}{j}")
    evalTactic (← `(tactic| obtain ⟨$(mkIdent (.mkSimple s!"{base}b{j}")), $(mkIdent (.mkSimple s!"{base}t{j}")), $rfl', $hn⟩ := list_cons $hS))
    hS := hn
  evalTactic (← `(tactic| obtain $rfl' := list_nil $hS))
  for j in [0:n] do evalTactic (← `(tactic| try clear $(mkIdent (.mkSimple s!"hl{base}{j}"))))
  listVars

elab "a64_facts" : tactic => do
  match ← splitFacts (← getMainGoal) with
  | some g => replaceMainGoal [g]
  | none => replaceMainGoal []

/-- The general part of an error of the simplifier. The rest may quote the contract. -/
def reason (msg : String) : String :=
  if (msg.splitOn "maximum recursion depth").length > 1 then "recursion depth"
  else if (msg.splitOn "maximum number of steps").length > 1 || (msg.splitOn "maxSteps").length > 1 then "number of steps"
  else if (msg.splitOn "heartbeats").length > 1 then "heartbeats"
  else if (msg.splitOn "no progress").length > 1 then "no progress" else "another error"

/-- Thousands of heartbeats for opening a precondition with a recursive definition, before such definitions stay as they stand. -/
def openBeats : Nat := 200000

/-- Unfold the precondition into facts. -/
elab "a64_pre" : tactic => do
  let g ← getMainGoal
  let hpre := mkIdent `hpre
  let c ← g.withContext do
    let some d := (← getLCtx).findFromUserName? `hpre | throwError "no hpre"
    let some (_, a, _) := (← instantiateMVars d.type).eq? | throwError "hpre"
    return a.getAppFn.constName?.getD .anonymous
  let c ← g.withContext do
    if c != ``Contract.pre then pure c else
      let some d := (← getLCtx).findFromUserName? `hpre | throwError "no hpre"
      let some (_, a, _) := (← instantiateMVars d.type).eq? | throwError "hpre"
      pure (a.getAppArgs[0]!.constName?.getD .anonymous)
  let v ← getConstInfoDefn c
  let some pre := v.value.getAppArgs[0]!.constName? | throwError "contract"
  let defs ← ownDefs pre
  let ids := (#[c] ++ defs).map fun n => mkIdent n
  foldedDefs.set #[]; flatDefs.set #[]
  let why ← IO.mkRef (none : Option String)
  let flat ← defs.filterM fun n => return !(← isRecursive n)
  let opening : TacticM Unit := do evalTactic (← `(tactic| simp [-BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, slice, le] at $hpre:ident))
  let t0 ← IO.monoMsNow
  -- Unfolding a recursive definition with a large number for its fuel can take minutes and then give up, or leave a term that nothing can use.
  -- So there is a limit first, if there is another way.
  let limited := flat.size < defs.size
  let saved ← saveState
  let late ← tryCatchRuntimeEx (do
      if limited then Core.withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := openBeats * 1000 }) opening
      else opening
      return false) fun ex => do
    saved.restore
    why.set (some (reason (← ex.toMessageData.toString)))
    return limited
  a64Log fun _ => return s!"precondition: {(← IO.monoMsNow) - t0} ms, {(← why.get).getD "opened"}"
  let unopened : TacticM Bool := do
    if (← getGoals).isEmpty then return false
    (← getMainGoal).withContext do
      let some d := (← getLCtx).findFromUserName? `hpre | return false
      let some (_, a, _) := (← instantiateMVars d.type).eq? | return false
      return a.getAppFn.constName? == some ``Contract.pre
  -- a recursive definition may have stopped this, and then nothing is known: once more, with such definitions as they stand
  if ← unopened then
    if flat.size < defs.size then
      let ids := (#[c] ++ flat).map fun n => mkIdent n
      try
        evalTactic (← `(tactic| simp [-BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, slice, le] at $hpre:ident))
        foldedDefs.set (← defs.filterM fun n => isRecursive n)
        flatDefs.set flat
        -- what `split` needs about the matches in these definitions: now, because a theorem of a path cannot hand it on
        for n in ← foldedDefs.get do
          let mut todo := [n]; let mut seen : NameSet := {}
          while !todo.isEmpty do
            let c :: rest := todo | break
            todo := rest
            if seen.contains c then continue
            seen := seen.insert c
            if (← getMatcherInfo? c).isSome then discard <| Match.getEquationsFor c
            -- the body of the definition is in a constant of its own
            else if n.isPrefixOf c then
              if let some (.defnInfo d) := (← getEnv).find? c then todo := d.value.getUsedConstants.toList ++ todo
        logInfo m!"the precondition was opened with recursive definitions as they stand ({(← why.get).getD "nothing to simplify"})"
      catch ex => why.set (some (reason (← ex.toMessageData.toString)))
  -- the definitions as they stand did not help either: then without the limit
  if late then if ← unopened then
    try opening; why.set none catch ex => why.set (some (reason (← ex.toMessageData.toString)))
  -- never silently: without the precondition no bound can be shown, and the first message would be about that bound
  if ← unopened then logWarning m!"the precondition was not opened: {(← why.get).getD "nothing to simplify"}"
  -- a pattern on the bytes of a region
  for _ in [0:4] do
    if (← getGoals).isEmpty then break
    let isMatch ← (← getMainGoal).withContext do
      let some d := (← getLCtx).findFromUserName? `hpre | return false
      let ty ← instantiateMVars d.type
      let some (_, a, _) := ty.eq? | return false
      return (← isMatcherApp a)
    unless isMatch do break
    evalTactic (← `(tactic| split at $hpre:ident <;> try contradiction))
    evalTactic (← `(tactic| all_goals (try simp only [List.cons.injEq, and_true, List.getD_cons_zero, List.getD_cons_succ] at *)))
    evalTactic (← `(tactic| all_goals a64_facts))
    evalTactic (← `(tactic| all_goals (try simp [-BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, slice, le] at $hpre:ident)))
  if !(← getGoals).isEmpty then
    evalTactic (← `(tactic| a64_facts))
    if !(← getGoals).isEmpty then
      listVars
      evalTactic (← `(tactic| try simp only [List.length_cons, List.length_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd] at *))
      evalTactic (← `(tactic| a64_facts))
      -- facts about lists that are explicit now
      let mut names := #[]
      if (← getGoals).isEmpty then return
      for d in ← (← getMainGoal).withContext getLCtx do
        if d.isImplementationDetail then continue
        let ty ← (← getMainGoal).withContext (instantiateMVars d.type)
        if [``Eq, ``LE.le, ``LT.lt, ``Not].any (ty.isAppOf ·) && (ty.find? fun x => (x.isAppOfArity ``List.take 3 || x.isAppOfArity ``List.drop 3 || x.isAppOfArity ``slice 3) && x.appArg!.isAppOf ``List.cons || x.isAppOfArity ``Decidable.decide 2).isSome then
          names := names.push d.fvarId
      for x in names do
        let some g ← (← getGoals).head?.mapM pure | return
        unless (← g.getDecl).lctx.contains x do continue
        let hS ← g.withContext <| Lean.Elab.Term.exprToSyntax (mkFVar x)
        evalTactic (← `(tactic| try simp [-BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, slice, le] at $(⟨hS⟩):term))
      if !(← getGoals).isEmpty then evalTactic (← `(tactic| a64_facts))
  -- one fact for each use of a recursive definition
  unless (← foldedDefs.get).isEmpty || (← getGoals).isEmpty do
    let gs ← factsOfRec (← getMainGoal)
    -- what still holds a definition that is not recursive (a function given to `map`, say) is of no use to arithmetic, and costs time at every step
    let flat ← defs.filterM fun n => return !(← isRecursive n)
    setGoals (← gs.mapM fun g => g.withContext do
      let mut g := g
      for d in ← getLCtx do
        if d.isImplementationDetail || !(← isProp d.type) then continue
        let ty ← instantiateMVars d.type
        -- a check `f .. = true` by recursion over a list is of use, whatever it compares with (`splitChain`)
        if let some (_, e, t) := ty.eq? then if t.isConstOf ``true then
          if let some f := e.getAppFn.constName? then if (← foldedDefs.get).contains f then continue
        if (ty.find? fun e => e.isConst && flat.contains e.constName!).isSome then
          a64Log fun _ => return "a fact of the precondition is left out"
          g ← try g.clear d.fvarId catch _ => pure g
      return g)

theorem ne_of_not_and {α : Sort u} {x v : α} {A : α → Prop} (h : ¬ (A x ∧ x = v)) (hA : A v) : ¬ x = v :=
  fun e => h ⟨e ▸ hA, e⟩

/-- Facts about a word that is known now: evaluate its number. -/
def evalFacts (g : MVarId) : X (Option MVarId) := g.withContext do
  let mut g := g
  let isLit (e : Expr) : Bool := e.isAppOfArity ``BitVec.toNat 2 && (wordLit? e.appArg!).isSome
  let c := (← read).sctx.setSimpTheorems #[]
  let procs := #[← Simp.getSimprocs]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Again || t.isAppOf ``Below then continue
    -- an equation of literals, which may settle a condition around it
    let settled := (t.find? fun e => e.isAppOfArity ``Eq 3 && (wordLit? e.appArg!).isSome && (wordLit? e.appFn!.appArg!).isSome).isSome
    unless settled || (t.find? isLit).isSome do continue
    let cx ← read
    let (c, procs) := if settled then (cx.sctx, cx.procs) else (c, procs)
    let r ← g.withContext do return (← simp t c procs).1
    if r.expr.isConstOf ``False then
      g.withContext do
        let h ← match r.proof? with | some p => mkEqMP p d.toExpr | none => pure (mkExpectedPropHint d.toExpr r.expr)
        g.assign (← mkFalseElim (← g.getType) h)
      return none
    let some (_, g') ← g.withContext (applySimpResultToLocalDecl g d.fvarId r false) | return none
    g := g'
  return some g

/-- What the new fact `l.getD k 0 = 0`, or its negation, says about the length of a string `l`. -/
def stringFact (g : MVarId) (P : Expr) (h : Expr) : MetaM MVarId := g.withContext do
  let (neg, e) := match P.not? with | some q => (true, q) | none => (false, P)
  let some (_, a, b) := e.eq? | return g
  unless a.isAppOfArity ``List.getD 4 && wordLit? b == some 0 do return g
  let l := a.getArg! 1
  let some k := natLit? (a.getArg! 2) | return g
  let len ← mkAppM ``List.length #[l]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, x, y) := (← instantiateMVars d.type).eq? | continue
    let (hs, x) ← if x.isAppOf ``HAdd.hAdd then pure (d.toExpr, x) else pure (← mkEqSymm d.toExpr, y)
    let_expr HAdd.hAdd _ _ _ _ i _ := x | continue
    unless i.isAppOf ``List.idxOf && i.appArg! == l do continue
    let some (h', t) ← observing? (do
      if neg then return (← mkAppM ``str_more #[hs, h], leE (mkNatLit (k + 2)) len)
      let h1 ← mkAppM ``str_end #[hs, h]
      -- the bound from the byte before this one
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let_expr LE.le _ _ n t := (← instantiateMVars d.type) | continue
        if t == len && (natLit? n).getD 0 ≥ k + 1 then
          return (← mkAppM ``Nat.le_antisymm #[h1, ← mkAppM ``Nat.le_trans #[mkExpectedPropHint (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (k + 1)) n boolRfl) (leE (mkNatLit (k + 1)) n), d.toExpr]], ← mkEq len (mkNatLit (k + 1)))
      return (h1, leE len (mkNatLit (k + 1)))) | return g
    -- weaker bounds go
    let mut g := g
    if neg then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        let_expr LE.le _ _ n t := (← instantiateMVars d.type) | continue
        if t == len && (natLit? n).isSome then g ← try g.clear d.fvarId catch _ => pure g
    return (← (← g.assert `hlen t h').intro1P).2
  return g

theorem not_or_mp {p q : Prop} (h : ¬ (p ∨ q)) : ¬ p ∧ ¬ q := ⟨fun x => h (.inl x), fun x => h (.inr x)⟩

/-- Use a new fact: substitute a variable, or rewrite the state with it. `none` if it settles the goal. -/
partial def absorb (g : MVarId) (h : FVarId) : X (Option MVarId) := do
  let g ← stringFact g (← g.withContext do instantiateMVars (← h.getType)) (mkFVar h)
  absorb' g h
where
 absorb' (g : MVarId) (h : FVarId) : X (Option MVarId) := g.withContext do
  let P ← instantiateMVars (← h.getType)
  if let some p := (P.not?).bind (·.not?) then
    if let some h' ← observing? (m := MetaM) (mkAppM ``not_not_mp #[mkFVar h]) then
      let (h', g') ← (← g.assert `h p h').intro1P
      let g' ← try g'.clear h catch _ => pure g'
      return ← absorb g' h'
  if P.isAppOfArity ``And 2 then
    let (h1, g1) ← (← g.assert `h P.appFn!.appArg! (mkApp3 (mkConst ``And.left) P.appFn!.appArg! P.appArg! (mkFVar h))).intro1P
    let (h2, g1) ← (← g1.assert `h P.appArg! (← g1.withContext <| mkAppM ``And.right #[mkFVar h])).intro1P
    let g1 ← try g1.clear h catch _ => pure g1
    let some g2 ← absorb g1 h1 | return none
    if (← g2.getDecl).lctx.contains h2 then return ← absorb g2 h2 else return some g2
  if !(← foldedDefs.get).isEmpty then
    -- of two ways only one may be possible
    let as (p : Expr) (pf : Expr) : X (Option MVarId) := do
      let (h', g') ← (← g.assert `h p pf).intro1P
      absorb (← try g'.clear h catch _ => pure g') h'
    if P.isAppOfArity ``Or 2 then
      let p := P.appFn!.appArg!; let q := P.appArg!
      if let (some n, _) ← (omegaProve (mkNot q)).run #[] then return ← as p (mkApp4 (mkConst ``Or.resolve_right) p q (mkFVar h) n)
      if let (some n, _) ← (omegaProve (mkNot p)).run #[] then return ← as q (mkApp4 (mkConst ``Or.resolve_left) p q (mkFVar h) n)
    if let some q := P.not? then
      if q.isAppOfArity ``Or 2 then
        return ← as (mkAnd (mkNot (q.appFn!.appArg!)) (mkNot q.appArg!)) (mkApp3 (mkConst ``not_or_mp) (q.appFn!.appArg!) q.appArg! (mkFVar h))
  if let some q := P.not? then
    -- `¬ (A ∧ x = v)` where `A` holds for `v`
    if q.isAppOfArity ``And 2 then
      let A := q.appFn!.appArg!
      if let some (α, x, v) := q.appArg!.eq? then
        if x.isFVar && !v.hasFVar then
          let f ← mkLambdaFVars #[x] A
          let Av := (mkApp f v).headBeta
          if !Av.hasFVar then
            if let some hA ← observing? (m := MetaM) (decideChecked Av) then
              let hne := mkAppN (mkConst ``ne_of_not_and [← getLevel α]) #[α, x, v, f, mkFVar h, hA]
              let (h', g') ← (← g.assert `h (mkNot q.appArg!) (mkExpectedPropHint hne (mkNot q.appArg!))).intro1P
              let g' ← try g'.clear h catch _ => pure g'
              return ← absorb g' h'
  if let some (_, a, b) := P.eq? then
    if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
      if let some g ← (observing? (m := MetaM) (subst g h) : MetaM _) then
        let some g ← renorm g none | return none
        return ← evalFacts g
  let some g ← renorm g (some h) | return none
  let some g ← compact g h | return some g
  -- an input whose bounds have met is known
  let eq? ← g.withContext do
    for d in (← getLCtx).decls.toList.reduceOption.reverse.take 3 do
      if d.type.isAppOfArity ``LE.le 4 then
        for x in [d.type.appFn!.appArg!, d.type.appArg!] do
          if x.isAppOfArity ``BitVec.toNat 2 && x.appArg!.isFVar then
            if let (some (n, f1), some (m, f2)) ← boundsOf x.appArg! then
              if n == m then
                let v := mkApp2 (mkConst ``BitVec.ofNat) x.appFn!.appArg! (mkNatLit n)
                return some (← mkEq x.appArg! v, mkAppN (mkConst ``eq_of_bounds) #[x.appFn!.appArg!, mkNatLit n, x.appArg!, mkFVar f1, mkFVar f2])
    return none
  let some (q, h) := eq? | return some g
  let (h, g) ← (← g.assert `h q h).intro1P
  absorb g h
 renorm (g : MVarId) (h? : Option FVarId) : X (Option MVarId) := g.withContext do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | return some g
    let c ← read
    let mut ctx := c.sctx
    let mut key : Option Expr := none
    if let some h := h? then
      let ts ← ({} : SimpTheorems).add (.fvar h) #[] (mkFVar h)
      ctx := ctx.setSimpTheorems (ctx.simpTheorems.push ts)
      let P ← instantiateMVars (← h.getType)
      if let some (_, a, b) := P.eq? then
        if (wordLit? b).isSome || b.isAppOf ``BitVec.ofNat then key := some a
      -- nothing to rewrite
      let hit (e : Expr) : Bool := (e.find? fun t => t.isAppOfArity ``ite 5 || some t == key).isSome
      unless hit w.r || hit w.f || hit w.C do return some g
    let dos (e : Expr) : MetaM (Expr × Expr) := do
      let (r, _) ← simp e ctx c.procs
      return (r.expr, ← r.getProof)
    let (r', hr) ← dos w.r
    let (f', hf) ← match w.f.getAppFnArgs with
      | (``subFlags, #[wE, a, b, _]) =>
        let some wn := natLit? wE | throwError "width"
        let (a', ha) ← dos a; let (b', hb) ← dos b
        pure (mkApp4 (mkConst ``subFlags) wE a' b' (bSub wn a' b'), mkApp7 (mkConst ``subFlags_congr) wE a a' b b' ha hb)
      | _ => pure (w.f, ← mkEqRefl w.f)
    let (C', hC) ← dos w.C
    let w' := { w with r := r', f := f', C := C' }
    let m ← mkFreshExprSyntheticOpaqueMVar w'.expr
    g.assign (← mkNamed ``WP.cast [(`E, w.E), (`G, w.G), (`r, w.r), (`pc, w.pc), (`f, w.f), (`C, w.C), (`Q, w.Q),
      (`r', r'), (`f', f'), (`C', C'), (`hr, hr), (`hf, hf), (`hC, hC), (`h, m)])
    return some m.mvarId!

/-- Facts without variables say nothing, unless they are false: then `none`, and the goal is done. -/
def dropClosed (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut g := g
  for d in (← getLCtx).decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if !t.hasFVar && !t.hasMVar && (← isProp t) then
      if t != mkConst ``True then
        if let some h ← observing? (if t.isConstOf ``False then return mkConst ``not_false else decideChecked (mkNot t)) then
          g.withContext do g.assign (← mkFalseElim (← g.getType) (if t.isConstOf ``False then d.toExpr else mkApp h d.toExpr))
          return none
      if let some g' ← observing? (g.clear d.fvarId) then g := g'
  return g

/-- A contradiction between the facts. -/
def refuteFacts (full : Bool := true) : Y (Option Expr) := do
  let mut facts : Std.HashMap Expr Expr := {}
  let mut hyps := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    if t.isAppOf ``Env.Ok || t.isAppOf ``Below || t.isAppOf ``Again || t.isForall && !t.isArrow then continue
    if t.isConstOf ``False then return some d.toExpr
    facts := facts.insert t d.toExpr
    hyps := hyps.push d.toExpr
  for (t, h) in facts do
    if let some p := t.not? then
      if let some h' := facts[p]? then return some (mkApp h h')
  let small ← smallBounds
  for x in hyps.toList.reverse.take 4 do
    let t ← instantiateMVars (← inferType x)
    if let some h ← truthProve (mkNot t) (hyps.filter (· != x)) (boundOf small) 14 true then return some (mkApp h x)
  if full then omegaProve (mkConst ``False) else return none

/-- Split a goal as the failed step asks. Empty array: no split possible. -/
def splitFor (g : MVarId) (wt : Want) : X (Option (Array MVarId)) := g.withContext do
  match wt with
  | .cond p =>
    let (s1, s2) ← g.byCases p `h
    let a ← absorb s1.mvarId s1.fvarId
    let b ← absorb s2.mvarId s2.fvarId
    return some (a.toArray ++ b.toArray)
  | .vars xs =>
    a64Log fun _ => return s!"split on {← xs.mapM (ppExpr ·)}: {← ppGoal g}"
    let small ← smallBounds
    for x in xs do
      let cands := match small[x]? with
        | some k => if k ≤ 7 then [(2 ^ k, false)] else none.toList
        | none => []
      -- most often the word is not small at all
      if cands.isEmpty then
        let num ← mkAppM ``BitVec.toNat #[x]
        let wn := ((← whnfR (← inferType x)).getAppArgs[0]?.bind fun w => w.nat? <|> natLit? w).getD 0
        let (h?, _) ← (omegaProve (← mkAppM ``LT.lt #[num, mkNatLit 72])).run #[]
        if h?.isNone then
          if wn < 16 then continue
          let (h?, _) ← (omegaProve (← mkAppM ``LE.le #[mkNatLit (2 ^ wn - 16), num])).run #[]
          if h?.isNone then continue
      for (n, top) in if !cands.isEmpty then cands else [(2, false), (4, false), (8, false), (16, false), (16, true), (24, false), (40, false), (72, false)] do
        let nat ← mkAppM ``BitVec.toNat #[x]
        let some w := (← whnfR (← inferType x)).getAppArgs[0]? | continue
        let some wn := w.nat? <|> natLit? w | continue
        let base := if top then 2 ^ wn - n else 0
        if top && wn < 16 then continue
        let ok ← if !cands.isEmpty then (do
            let some (_, h) ← boundOf small (← mkAppM ``BitVec.toNat #[x]) | return none
            return some h : MetaM (Option Expr)) else pure none
        let (ok, _) ← if ok.isSome then pure (ok, #[]) else (omegaProve (← if top then mkAppM ``LE.le #[mkNatLit base, nat] else mkAppM ``LT.lt #[nat, mkNatLit n])).run #[]
        if ok.isSome then
          let mut out := #[]
          let mut g := g
          -- bounds that are known already
          let (lo, hi) ← if top then pure (none, none) else boundsOf x
          let from_ := (lo.map (·.1)).getD 0
          let to_ := min n ((hi.map (·.1 + 1)).getD n)
          for k in [from_:to_] do
            let lit := mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit (base + k))
            let p ← mkEq x lit
            let (d, _) ← g.withContext ((decideP p).run #[])
            match d with
            | .no hp =>
              let (_, g') ← (← g.assert `hne (mkNot p) (← g.withContext (mkAppM ``of_eq_false #[hp]))).intro1P
              g := g'
              continue
            | _ => pure ()
            let (s1, s2) ← g.byCases p `h
            if let some a ← absorb s1.mvarId s1.fvarId then if let some a ← dropClosed a then out := out.push a
            g := s2.mvarId
          -- the rest is impossible
          g.withContext do
            let (h, _) ← refuteFacts.run #[]
            let some h := h | throwError "enumeration of {x} is not complete"
            g.assign (← mkFalseElim (← g.getType) h)
          return some out
    return none
  | .bounds t =>
    let some w ← widthOf? t | return none
    let x := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) t
    let low (n : Nat) : X (Option Expr) := return (← (omegaProve (leE (mkNatLit n) x)).run #[]).1
    let high (n : Nat) : X (Option Expr) := return (← (omegaProve (leE x (mkNatLit n))).run #[]).1
    let (lo0, hi0) ← boundsOf t
    let mut g := g
    if hi0.isNone then
      let mut best := (2 ^ w - 1, mkExpectedPropHint (← mkAppM ``Nat.le_sub_one_of_lt #[← mkAppM ``BitVec.isLt #[t]]) (leE x (mkNatLit (2 ^ w - 1))))
      if let some h ← high 1024 then
        best := (1024, h)
        let mut a := 0  -- too small, as far as known
        for _ in [0:10] do
          if a + 1 ≥ best.1 then break
          let m := (a + best.1) / 2
          match ← high m with
          | some h => best := (m, h)
          | none => a := m
      g := (← (← g.assert `hbnd (leE x (mkNatLit best.1)) best.2).intro1P).2
    if lo0.isNone then
      let mut best := (0, mkExpectedPropHint (← mkAppM ``Nat.zero_le #[x]) (leE (mkNatLit 0) x))
      let mut top := 1
      for _ in [0:10] do
        match ← low top with
        | some h => best := (top, h); top := 2 * top
        | none => break
      for _ in [0:10] do
        if best.1 + 1 ≥ top then break
        let m := (best.1 + top) / 2
        match ← low m with
        | some h => best := (m, h)
        | none => top := m
      g := (← (← g.assert `hbnd (leE (mkNatLit best.1) x) best.2).intro1P).2
    return some #[g]

/-- Words in the exponents of the facts: `omega` can't use such a fact before they are known. -/
def exponents : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let ty ← instantiateMVars d.type
    let mut todo := #[ty]
    let mut n := 0
    while !todo.isEmpty && n < 2000 do
      let e := todo.back!; todo := todo.pop; n := n + 1
      if let .app .. := e then
        if e.isAppOfArity ``HPow.hPow 6 && !e.hasLooseBVars then
          for x in ← smallVars e.appArg! do unless out.contains x do out := out.push x
        todo := todo ++ e.getAppArgs
  return out

/-- Words that the length of a region depends on. -/
def lengthWords : MetaM (Array Expr) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || !(← isProp d.type) then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isAppOfArity ``List.length 2 && a.appArg!.isFVar && (natLit? b).isNone do continue
    for x in ← smallVars b do unless out.contains x do out := out.push x
  return out

/-- Add the constants `ns` of `src`, and all that they need, to the environment of the chain. The kernel checks each of them there, in a task that
follows the one before and that goes before new paths. A constant that `src` doesn't have comes from a path that ended earlier, so the chain has it already.
After an error of the run the tasks that are left end at once. -/
def Chain.add (c : Chain) (failed : IO.Ref (Option Exception)) (src : Environment) (ns : Array Name) : CoreM Unit := do
  let opts ← getOptions
  let act (env : Environment) : EIO Exception Environment := do
    let kenv := env.checked.get
    -- a constant comes after those that it uses
    let mut new : Array ConstantInfo := #[]
    let mut todo := ns.toList.map fun n => (n, none)
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let (n, ready) :: rest := todo | break
      todo := rest
      if let some info := ready then
        new := new.push info
        continue
      if seen.contains n then continue
      seen := seen.insert n
      if (kenv.find? n).isSome then continue
      let some info := src.find? n | throw (.error .missing m!"unknown constant {n}")
      todo := info.getUsedConstantsAsSet.foldl (fun l u => (u, none) :: l) ((n, some info) :: todo)
    -- parts that these constants have in common are one object from here on: less to check and half as much to write
    let vals := ShareCommon.shareCommon' (new.map fun i => (i.type, i.value? (allowOpaque := true)))
    let mut env := env
    for info in new, (ty, val?) in vals do
      if let some ex ← failed.get then throw ex
      let decl ← match info, val? with
        | .thmInfo v, some val => pure (.thmDecl { v with type := ty, value := val })
        | .defnInfo v, some val => pure (.defnDecl { v with type := ty, value := val })
        | _, _ => throw (.error .missing m!"constant {info.name}")
      match env.addDeclCore (Core.getMaxHeartbeats opts).toUSize (maxRecDepth.get opts).toUSize decl none with
      | .ok e => env := e
      | .error e => throw (.error .missing (e.toMessageData opts))
    return env
  c.atomically do
    let t ← get
    set (← (EIO.mapTask (t := t) (prio := .max) fun
      | .ok env => act env
      | .error e => throw e : BaseIO _))

/-- Prove `g` by `act`, with the kernel's work in a chain beside it. This thread leaves out the kernel as the others do: what it proves goes the same
way. At the end the environment is the one that the kernel has checked. If it has refused something, that is an error here, so the caller goes on
as after any other failure of `act`. -/
def withChain {α : Type} (failed : IO.Ref (Option Exception)) (g : MVarId) (act : Chain → MetaM α) : MetaM α := do
  let c : Chain ← Std.Mutex.new (Task.pure (Except.ok (← getEnv)))
  try
    let r ← withOptions (fun o => o.setBool `debug.skipKernelTC true) (act c)
    c.add failed (← getEnv) (← instantiateMVars (mkMVar g)).getUsedConstants
    match ← IO.wait (← c.atomically get) with
    | .ok env => setEnv env; return r
    | .error e => throw e
  catch ex => failed.modify (·.or (some ex)); throw ex

/-- Prove a goal as a theorem of its own. What was built on the way is given back to the memory, and the kernel starts with
empty caches. -/
def isolated (g : MVarId) (act : MVarId → X Unit) : X Unit := do
  let saved ← Meta.saveState
  let nat := (← get).nat
  let st ← get
  act g
  let ty ← instantiateMVars (← g.getType)
  let h ← instantiateMVars (mkMVar g)
  if h.hasMVar || h.hasSorry then throwError "open goals"
  -- equal parts are one object from here on: comparing them again and again took most of the time for long memories
  let (ty, h) := ShareCommon.shareCommon' (ty, h)
  let h ← g.withContext <| auxThm "path" ty h
  let env ← getEnv
  let tasks := (← getThe Core.State).snapshotTasks
  saved.restore
  setEnv env
  -- the kernel checks the theorem in one of these tasks, which also holds its error if there is one
  modifyThe Core.State fun s => { s with snapshotTasks := tasks }
  if let some c := (← read).chain then c.add (← read).failed env h.getUsedConstants
  -- what this path has learnt about loops is not for the next one, or the result would depend on which paths run in another thread
  modify fun s => { s with nat := nat, unroll := st.unroll, opens := st.opens, due := st.due, hopeless := st.hopeless, passed := st.passed, turns := st.turns, atHead := st.atHead, walkHead := st.walkHead }
  g.assign h

/-- Add the constant `n` of other environments, and all that it needs. The kernel checks each of them here. -/
partial def adopt (srcs : Array Environment) (n : Name) : CoreM Unit := do
  if (← getEnv).contains n then return
  let some info := srcs.findSome? fun e => e.find? n | throwError "unknown constant {n}"
  for c in info.getUsedConstantsAsSet do adopt srcs c
  match info with
  | .thmInfo v => addDecl (.thmDecl v)
  | .defnInfo v => addDecl (.defnDecl v)
  | _ => throwError "constant {n}"

/-- Prove `g` in a thread of its own. The result is the action that waits for the proof and assigns `g`. The thread leaves out the
kernel. Its theorems reach the main thread, however deep it was started, and `adopt` has the kernel check them there. In a run with a `Chain` they are there already. -/
def forked (g : MVarId) (act : MVarId → X Unit) : X (X Unit) := do
  let cx ← read; let es ← get
  let mc ← readThe Meta.Context; let ms ← getThe Meta.State
  let body (_ : Unit) : CoreM (Expr × Array Environment) := do
    let run : MetaM (Expr × Array Environment) := do
      let (_, es) ← ((isolated g act).run cx).run { es with envs := some #[] }
      return (← instantiateMVars (mkMVar g), (es.envs.getD #[]).push (← getEnv))
    try withOptions (fun o => o.setBool `debug.skipKernelTC true) (run.run' mc ms)
    catch ex => cx.failed.modify (·.or (some ex)); throw ex
  let f ← Core.wrapAsync body none
  let t ← EIO.asTask (f ())
  return do
    let (h, envs) ← match ← IO.wait t with
      | .ok r => pure r
      | .error e => throw e
    if (← read).chain.isSome then return ← g.assign h
    match (← get).envs with
    | some es => modify fun s => { s with envs := some (es ++ envs) }
    | none => for c in h.getUsedConstants do adopt envs c
    g.assign h

/-- The call of `simp` that evaluates a contract, with the definitions `ids`. -/
def postSimp (ids : Array Ident) : CoreM (TSyntax `tactic) := `(tactic| simp (maxSteps := 2000000) [-Int.natCast_shiftRight, -BitVec.toInt_setWidth, -BitVec.toInt_srem, -BitVec.toInt_add, -BitVec.toInt_sub, -BitVec.toInt_ushiftRight, -BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, -BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -BitVec.toNat_and, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_not, -BitVec.toNat_shiftLeft, -BitVec.toNat_ushiftRight, -BitVec.toNat_add, -BitVec.toNat_sub, -BitVec.toNat_neg, -BitVec.toNat_mul, -BitVec.extractLsb'_toNat, magicShr, magicExt, quotWidth, iteStep, linAdd, linSub, litFirst, msbLit, joinOr, joinExt, lowMask, extApp, setApp, shrApp, appDiv, appMod, appShr, wireOr, wireAnd, wireApp, wireShl, wireShr, wireRor, wireExt, wireSet, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, slice, le])

/-- What the postcondition asks about the list of the fact `r`. -/
def questionsOf (w : WPv) (r : RecFact) : MetaM (Array Expr) := do
  let #[_, _, cE, vs, bss, _] := w.Q.getAppArgs | return #[]
  let some c := cE.constName? | return #[]
  let v ← getConstInfoDefn c
  let some post := v.value.getAppArgs[1]!.constName? | return #[]
  let flat ← (← ownDefs post).filterM fun n => return !(← isRecursive n)
  withLocalDeclD `ret wordTy fun ret => do
    withLocalDeclD `outs (← inferType bss) fun outs => do
      let p ← mkEq (← mkAppM ``Contract.post #[cE, ← mkAppM ``In.mk #[vs, bss], ← mkAppM ``Out.mk #[ret, outs]]) (mkConst ``true)
      let m ← mkFreshExprSyntheticOpaqueMVar p
      let mut g := m.mvarId!
      let mut ids := (#[c] ++ flat).map fun n => mkIdent n
      for (r, k) in (← recFacts).zipIdx do
        let n := Name.mkSimple s!"hrec{k}"
        g := (← (← g.assert n (← r.h.getType) (mkFVar r.h)).intro n).2
        ids := ids.push (mkIdent n)
      let gs ← try runScript g (← postSimp ids) catch ex => a64Log (fun _ => return s!"questions: {← ex.toMessageData.toString}"); pure []
      let some last := gs.head? | return #[]
      last.withContext do
        a64Log fun _ => return s!"questions in {← ppExpr (← last.getType)}"
        return (questions (← instantiateMVars (← last.getType)) r.list).filter fun q => !(q.containsFVar ret.fvarId!) && !(q.containsFVar outs.fvarId!)

mutual
/-- Run all paths, and `finish` each goal at the return address. After a split, each path is a theorem of its own. -/
partial def runAll (finish : MVarId → X Unit) (g : MVarId) : X Unit := do
  if (← get).steps > (← read).maxSteps then throwError "step limit"
  if let some ex ← (← read).failed.get then throw ex
  let ty := (← instantiateMVars (← g.getType)).consumeMData
  match wp? ty with
  | none => finish g
  | some w =>
    -- loops that follow the links of a recursive fact
    if !(← foldedDefs.get).isEmpty then
      if let some a := wordLit? w.pc then
        unless (← get).walkHead do
          let ih? ← g.withContext do
            return (← getLCtx).decls.toList.reduceOption.reverse.find? fun d => d.type.isAppOfArity ``Below 2 && natLit? (d.type.getArg! 0) == some a
          if let some ih := ih? then
            let some m := (← get).misfit | throwError "walk"
            return ← closeWalk g w ih m
          if (← lastBranch? a).isSome then if ← walkAt finish g w a then return
    -- loops with an unknown number of iterations
    if (← get).summ then
      let a? := wordLit? w.pc
      let isIn (h e : Nat) : Bool := match a? with | some a => h ≤ a && a ≤ e | none => false
      if (← get).atHead then modify fun s => { s with atHead := false }
      -- this loop has its claim: no trial runs for another summary, which would ask for the record number as a literal
      else if !(← get).walkHead then
        if let some (ih, h, e) ← insideLoop? g then
          if a? == some h then return ← closeAny g w ih
          unless isIn h e do
            let (g, eq?) ← leaveLoop g w ih
            match eq? with
            | none => return ← runAll finish g
            | some f => if let some g ← absorb g f then runAll finish g
                        return
        modify fun s => { s with unroll := s.unroll.filter fun (h, e) => isIn h e }
        if let some a := a? then
          if !(← foldedDefs.get).isEmpty then
            if let some g ← startRecs g w a then
              modify fun s => { s with atHead := true }
              return ← runAll finish g
          match ← startAny g w a with
          | .summary g =>
            modify fun s => { s with atHead := true }
            return ← runAll finish g
          | .split x =>
            if let some new ← splitFor g x then return ← allPaths finish new
            if let some (e, _) ← lastBranch? a then modify fun s => { s with unroll := (a, e) :: s.unroll }
          | .none => pure ()
    else if let (some _, some a) := ((← get).due, wordLit? w.pc) then
      if ← summaryDueAny g w a then
        dueFired.set true
        throwError "a loop with a summary"
    -- after a loop with a summary that was unrolled, a later one turns again and again (`LoopLater.lean`)
    if let some a := wordLit? w.pc then
      if ← laterDue g w a then throwError "a loop with a summary, after one that was unrolled"
    -- the lemma about the instruction must outlive a failed step
    if let some a := wordLit? w.pc then discard <| site a
    let saved ← Meta.saveState
    let nst := (← get).steps; a64Log fun _ => return s!"{← IO.monoMsNow} pc {(wordLit? w.pc).getD 0} steps {nst}"
    modify fun s => { s with want := none, fresh := #[], loops := true, tabOpen := none }
    let res : Except MessageData (Option (Array MVarId)) ← (try return .ok (← stepWP g w) catch ex => return .error ex.toMessageData)
    modify fun s => { s with loops := false }
    let withFresh (new : Array MVarId) : X (Array MVarId) := do
      let fresh := (← get).fresh
      let mut new' := #[]
      for g in new do
        match fresh.find? (·.1 == g) with
        | none => new' := new'.push g
        | some (_, h) => if let some g ← absorb g h then new' := new'.push g
      return new'
    let new ← match res with
      | .ok none => finish g; return
      | .ok (some new) =>
        -- a split before this step leaves the goal at the head
        modify fun s => { s with walkHead := false }
        withFresh new
      | .error msg =>
        let st ← get
        saved.restore
        set { st with want := none }
        let new? ← match st.want with
          | none => pure none
          | some wt => splitFor g wt
        match new? with
        | some new => pure new
        | none =>
          -- a path that is not possible
          let (h?, _) ← g.withContext (refuteFacts.run #[])
          match h? with
          | some h => g.withContext do g.assign (← mkFalseElim (← g.getType) h)
                      return
          | none =>
            if let some new ← splitFor g (.vars (← g.withContext exponents)) then pure new else
              -- a load from a table at an index without a bound, and nothing to split: once more with the rules for long tables
              let again ← if st.tabOpen.isNone then pure none else do
                modify fun s => { s with want := none, fresh := #[], loops := true, tabLong := true }
                let r ← (try stepWP g w catch _ => pure none)
                modify fun s => { s with loops := false, tabLong := false }
                pure r
              let some new := again | do
                saved.restore
                throwError "at {w.pc}: {msg}\n{← ppGoal g}"
              withFresh new
    if new.size != 1 then
      if let some a := wordLit? w.pc then
        let n := (← get).opens.getD a 0 + 1
        modify fun s => { s with opens := s.opens.insert a n, due := if s.summ then none else some a }
        loopStat.modify fun s => { s with opens := max s.opens n }
    allPaths finish new

/-- A loop that follows links, at its head. The guess what belongs to the claim gets smaller with each round. -/
partial def walkAt (finish : MVarId → X Unit) (g : MVarId) (w : WPv) (a : Nat) : X Bool := do
  let mut bad : Misfit := (#[], #[])
  for _ in [0:6] do
    let saved ← Meta.saveState; let st ← get
    let m ← IO.mkRef ((#[], #[]) : Misfit)
    let some new ← startWalk g w a (fun r => questionsOf w r) bad | return false
    modify fun s => { s with misfit := some m }
    try
      for g in new do
        if let some h := (← g.withContext (refuteFacts.run #[])).1 then
          g.withContext do g.assign (← mkFalseElim (← g.getType) h)
          continue
        let some g ← evalFacts g | continue
        modify fun s => { s with walkHead := true }
        isolated g (runAll finish)
      modify fun s => { s with misfit := st.misfit, walkHead := false }
      loopStat.modify fun s => { s with used := a :: s.used }
      return true
    catch ex =>
      let more ← m.get
      a64Log fun _ => return s!"walk {a}: {more.1} {more.2} {← ex.toMessageData.toString}"
      if more.1.isEmpty && more.2.isEmpty then throw ex
      saved.restore; set st
      bad := (bad.1 ++ more.1.filter (!bad.1.contains ·), bad.2 ++ more.2)
  throwError "walk: no claim that an iteration keeps"

partial def allPaths (finish : MVarId → X Unit) (new : Array MVarId) : X Unit := do
  if let #[g] := new then runAll finish g
  else if (← get).misfit.isSome then for g in new do isolated g (runAll finish)
  else
    -- the processor has a second core
    let joins ← new.pop.mapM fun g => forked g (runAll finish)
    if let some g := new.back? then isolated g (runAll finish)
    for j in joins do j
end

/-- Case split on the shape of the input, given by the parameters. -/
elab "a64_shape" : tactic => do
  startEnv.set (some (← getEnv))
  codeCache.set {}; loopStat.set {}; asked.set {}; withSummaries.set false; resetLater; askedCell.set {}; cellRun.set false; cellOff.set false; cellUsed.set false
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let (any, sig) ← match_expr ty with
    | MeetsContract _ sig _ => pure (false, sig)
    | MeetsContractAnyData _ sig _ => pure (true, sig)
    | _ => throwError "not a MeetsContract goal"
  let s ← unsafe evalE (List Param) (mkApp (mkConst ``List [0]) (mkConst ``Param)) (mkApp (mkConst ``Signature.params) sig)
  if any then
    evalTactic (← `(tactic| refine meetsAny_of (by decide) ?_))
    evalTactic (← `(tactic| intro $(mkIdent `fD):ident))
  else evalTactic (← `(tactic| refine meets_of (by decide) ?_))
  evalTactic (← `(tactic| intro $(mkIdent `vs) $(mkIdent `bss) $(mkIdent `as) $(mkIdent `b) $(mkIdent `E) $(mkIdent `r) $(mkIdent `f) $(mkIdent `fS)
     $(mkIdent `hpre) $(mkIdent `hty) $(mkIdent `hlen) $(mkIdent `hE) $(mkIdent `hb) $(mkIdent `hnn) $(mkIdent `hargs) $(mkIdent `hsp) $(mkIdent `hlr)))
  let rfl' := mkIdent `rfl
  let mut k := 0; let mut nr := 0; let mut j := 0
  let nm (base : Name) (j : Nat) : Ident := mkIdent (if j == 0 then base else .mkSimple s!"{base}{j}")
  for p in s do
    let x := mkIdent (.mkSimple s!"x{k}")
    let hty := nm `hty j; let vs' := nm `vs (j + 1); let hty' := nm `hty (j + 1)
    match p with
    | .int n _ => evalTactic (← `(tactic| obtain ⟨$x, $vs', $rfl', $hty'⟩ := typed_int $(quote (8 * n)) (by decide) (by decide) $hty))
    | .region _ =>
      let B := mkIdent (.mkSimple s!"B{nr}"); let a := mkIdent (.mkSimple s!"a{nr}")
      evalTactic (← `(tactic| obtain ⟨$B, $(nm `bss (nr + 1)), $rfl', $hty'⟩ := typed_region $hty))
      evalTactic (← `(tactic| obtain ⟨$a, $(nm `as (nr + 1)), $rfl', $(nm `hlen (nr + 1))⟩ := len_cons $(nm `hlen nr)))
      evalTactic (← `(tactic| clear $(nm `hlen nr)))
      nr := nr + 1
    evalTactic (← `(tactic| clear $hty))
    if p matches .int .. then k := k + 1
    j := j + 1
  evalTactic (← `(tactic| obtain ⟨$rfl', $rfl'⟩ := typed_nil $(nm `hty j)))
  evalTactic (← `(tactic| obtain $rfl' := len_nil $(nm `hlen nr)))
  evalTactic (← `(tactic| clear $(nm `hty j) $(nm `hlen nr)))

theorem Env.Ok.bounds {E : Env} {img G} (h : E.Ok img G) : ∀ g ∈ G, g.1.toNat + g.2 < 2 ^ 64 := h.bound

/-- Put the goal of `a64_shape` into the form that the executor works on. -/
elab "a64_init" : tactic => do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  let (imgE, sigE, _) ← g.withContext do
    let hE ← findOk w.E
    let args := (← inferType hE).getAppArgs
    let sg := (args[2]!.getAppArgs)[1]!
    return (args[1]!, sg, ())
  let hE := mkIdent `hE; let hargs := mkIdent `hargs; let hsp := mkIdent `hsp; let hlr := mkIdent `hlr; let hb := mkIdent `hb
  let hnn := mkIdent `hnn; let r := mkIdent `r
  let he ← g.withContext do
    let v ← getConstInfoDefn imgE.constName!
    let some n ← getBitVecValue? v.value.getAppArgs[1]! | throwError "entry"
    let e := wordLit n.2.toNat
    mkExpectedTypeHint (← mkEqRefl e) (← mkEq (mkApp (mkConst ``Image.entry) imgE) e)
  let hd ← g.withContext do
    let lhs := mkApp (mkConst ``Image.data) imgE
    let v ← getConstInfoDefn imgE.constName!
    let d := v.value.getAppArgs[3]!
    mkExpectedTypeHint (← mkEqRefl d) (← mkEq lhs d)
  let g ← g.assert `a64_entry (← inferType he) he
  let (_, g) ← g.intro1P
  let g ← g.assert `a64_data (← inferType hd) hd
  let (_, g) ← g.intro1P
  replaceMainGoal [g]
  let ce := mkIdent `a64_entry; let cd := mkIdent `a64_data
  evalTactic (← `(tactic| simp only [$ce:ident, $cd:ident, segs, conts, contsAny, dataAny, putArgs, argSize, place, $(mkIdent sigE.constName!):ident, List.map_nil,
    List.map_cons, List.nil_append, List.cons_append, List.zipWith_cons_cons, List.zipWith_nil_left, List.zipWith_nil_right, List.foldr_cons, List.foldr_nil, Signature.argBytes,
    List.length_cons, List.length_nil, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, forall_const, BitVec.setWidth_eq,
    Nat.zero_add, Nat.reduceMul, Nat.reduceLeDiff, Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.mul_zero, Nat.add_zero, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Nat.not_lt_zero, Nat.lt_irrefl] at $hE:ident $hargs:ident $hsp:ident $hb:ident ⊢))
  evalTactic (← `(tactic| simp only [List.mem_cons, List.not_mem_nil, not_or, or_false, not_false_eq_true, and_true, zero_ne] at $hnn:ident))
  evalTactic (← `(tactic| clear $ce $cd))
  -- one equation per argument in a register
  let s ← unsafe evalE (List Param) (mkApp (mkConst ``List [0]) (mkConst ``Param)) (mkApp (mkConst ``Signature.params) sigE)
  let n := min s.length 8
  let mut eqs : Array Ident := #[]
  for (p, i) in (s.take 8).zipIdx do
    let hi := mkIdent (.mkSimple s!"harg{i}")
    let this ← if i == n - 1 then `(term| $hargs) else `(term| And.left $hargs)
    let lem : TSyntax `term := match p with
      | .int 1 _ => mkIdent ``arg1 | .int 2 _ => mkIdent ``arg2 | .int 4 _ => mkIdent ``arg4 | _ => mkIdent ``arg8
    match p with
    | .int 1 _ | .int 2 _ | .int 4 _ => evalTactic (← `(tactic| obtain ⟨$(mkIdent (.mkSimple s!"u{i}")), $hi⟩ := $lem $this))
    | _ => evalTactic (← `(tactic| have $hi := $lem $this))
    unless i == n - 1 do evalTactic (← `(tactic| replace $hargs := And.right $hargs))
    eqs := eqs.push hi
  evalTactic (← `(tactic| rw [regs_eta $r]))
  let known := eqs ++ #[hsp, hlr]
  evalTactic (← `(tactic| simp only [$[$known:ident],*]))
  evalTactic (← `(tactic| clear $hsp $hlr))
  evalTactic (← `(tactic| try clear $hargs))
  for h in eqs do evalTactic (← `(tactic| clear $h))
  let hbd := mkIdent `hbd
  evalTactic (← `(tactic| have $hbd := Env.Ok.bounds $hE))
  evalTactic (← `(tactic| simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at $hbd:ident))
  evalTactic (← `(tactic| have $(mkIdent `halign) := align_and $hb (by decide)))
  for k in [0:33] do
    let i := quote k
    evalTactic (← `(tactic| try generalize $r $i = $(mkIdent (.mkSimple s!"r{k}"))))

/-- Contents of a region at the end as a list: explicit for a literal size. -/
def outList (vals : Array Expr) (n m : Expr) : X (Expr × Option Expr) := do
  let some k := natLit? n | return (mkApp2 (mkConst ``mout) n m, none)
  let raw := mkApp2 (mkConst ``mout) n m
  -- what a loop has filled is compared index by index
  if hasFill m then return (raw, none)
  let (l, h) ← absEq (m := X) vals raw fun sub _ => do
    let m := sub m
    let mut bs := []
    for j in [0:k] do
      let some b ← byteAt m j | throwError "byte {j}"
      bs := b :: bs
    let l ← mkListLit (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs.reverse
    return (l, ← mkEqRefl l)
  let r ← sv l
  return (r.expr, some (← mkEqTrans h (← r.getProof)))

theorem outs_nil : List.zipWith (fun (m : Mm) (bs : List Byte) => mout bs.length m) [] [] = [] := rfl

open Lean Elab Command in
/- Registers that a function must leave as they were, from the lists of values. -/
run_cmd do
  let cmd (s : String) : CommandElabM Unit := do
    match Parser.runParserCategory (← getEnv) `command s with
    | .ok stx => elabCommand stx
    | .error e => throwError e
  let ks := (List.range 11).map (· + 19) ++ [31]
  let names (c : String) := " ".intercalate ((List.range 33).map fun i => s!"{c}{i}")
  let hs := ks.map fun k => s!"(h{k} : a{k} = b{k})"
  let concl := ks.map fun k => s!"r' {k} = r {k}"
  cmd s!"theorem saved_of \{{names "a"} {names "b"} : Word} {" ".intercalate hs} :
    let r' := regs {names "a"}; let r := regs {names "b"}
    {" ∧ ".intercalate concl} := ⟨{", ".intercalate (ks.map fun k => s!"h{k}")}⟩"

theorem post_of {img g c vs bss r r'} {C' : List Mm} (h1 : r' 19 = r 19 ∧ r' 20 = r 20 ∧ r' 21 = r 21 ∧ r' 22 = r 22 ∧ r' 23 = r 23 ∧ r' 24 = r 24 ∧
      r' 25 = r 25 ∧ r' 26 = r 26 ∧ r' 27 = r 27 ∧ r' 28 = r 28 ∧ r' 29 = r 29 ∧ r' 31 = r 31)
    {k : Nat} (hk : img.data.length = k) {ret : BitVec 64} (hr : resR g.result r' = ret) {outs : List (List Byte)}
    (ho : List.zipWith (fun (m : Mm) bs => mout bs.length m) (C'.drop (k + 1)) bss = outs)
    (h3 : roOk g.params bss (C'.drop (k + 1)))
    (h4 : c.post ⟨vs, bss⟩ ⟨ret, outs⟩ = true) : Post img g c vs bss r r' C' := by
  subst hk hr ho
  exact ⟨h1, h4, h3⟩

theorem outs_cons {m : Mm} {n : Nat} {l : List Byte} {ms : List Mm} {b : List Byte} {bs ls : List (List Byte)} (hn : b.length = n) (h : mout n m = l)
    (h' : List.zipWith (fun (m : Mm) (bs : List Byte) => mout bs.length m) ms bs = ls) :
    List.zipWith (fun (m : Mm) (bs : List Byte) => mout bs.length m) (m :: ms) (b :: bs) = l :: ls := by
  subst hn h h'; rfl

/-- By the truth table, for goals about few input bits. -/
def byTruth (g : MVarId) : MetaM Bool := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let mut hyps := #[]
  let small ← smallBounds
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    if t.isAppOf ``Env.Ok || t.isAppOf ``Below || t.isAppOf ``Again || t.isForall && !t.isArrow then continue
    hyps := hyps.push d.toExpr
  let narrow := boundOf small
  if ty.isConstOf ``False then
    -- one of the facts contradicts the others
    let xs := hyps.toList.reverse.take 6
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      let some h ← truthProve (mkNot t) (hyps.filter (· != x)) narrow | continue
      let h := mkApp h x
      g.assign (← mkAuxTheorem ty h (zetaDelta := true))
      return true
    return false
  -- most often the facts don't matter
  let h0? ← if hyps.size > 6 then truthProve ty #[] narrow else pure none
  let h? ← if h0?.isSome then pure h0? else truthProve ty hyps narrow
  -- a table of the image at an index of many bits: block by block, for a few bits more
  let h? ← if h?.isSome then pure h? else truthProve ty hyps narrow (maxBits := 22) (blk := true)
  let h? ← if h?.isSome then pure h? else do
    -- a few bits too many
    let xs ← smallVars ty
    let ws ← xs.mapM fun x => do return ((← whnfR (← inferType x)).getAppArgs[0]!.nat?).getD 1000
    let n := ws.foldl (· + ·) 0
    if n ≤ 20 || n > 24 then return false
    let some (x, w) := (xs.zip ws).foldl (init := none) fun (m : Option (Expr × Nat)) p => if (m.map (·.2)).getD 0 < p.2 then some p else m | return false
    let _ := w
    truthSplit ty x (n - (if n > 22 then 19 else 18))
  let some h := h? | return false
  let h ← auxThm "goal by truth table" ty h
  g.assign h
  return true

attribute [a64_post] List.countP_cons List.countP_nil List.count_cons List.count_nil List.filter_cons List.filter_nil List.all_cons List.any_cons

theorem list_lit {l : List Byte} {n : Nat} (h : l.length = n) : l = (List.range n).map fun i => l.getD i 0 := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- `fun l => e`, where `l` is read as a whole: not the places that read one element, the length, or compare the region with its contents. -/
def wholeList (e : Expr) (l : Expr) : MetaM (Option Expr) := do
  withLocalDeclD `x (← inferType l) fun x => do
    let rec go (e : Expr) : Expr :=
      if e.isAppOfArity ``List.getD 4 && e.getArg! 1 == l || e.isAppOfArity ``List.length 2 && e.appArg! == l then e
      else if e.isAppOfArity ``Eq 3 && (e.appArg! == l || e.appFn!.appArg! == l) then e
      else if e == l then x else
      match e with
      | .app f a => .app (go f) (go a)
      | .lam n t b i => .lam n (go t) (go b) i
      | .forallE n t b i => .forallE n (go t) (go b) i
      | .mdata _ b => go b
      | .proj n i b => .proj n i (go b)
      | .letE n t v b nd => .letE n (go t) (go v) (go b) nd
      | e => e
    let e := go e
    if e.containsFVar x.fvarId! then return some (← mkLambdaFVars #[x] e) else return none

/-- Regions of known, small size that the goal reads as a whole: written element by element, in the goal and in the facts about them.
Gives the new facts. `none` if there is no such region. -/
def explicitLists (g : MVarId) : MetaM (Option (MVarId × Array FVarId)) := g.withContext do
  let mut lists : Array (Expr × Expr × Expr) := #[]
  let β := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let mut inGoal := false
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let some n := natLit? b | continue
    unless a.isAppOfArity ``List.length 2 && a.appArg!.isFVar && n ≤ 64 do continue
    let l := a.appArg!
    if (← wholeList (← instantiateMVars (← g.getType)) l).isSome then inGoal := true
    let els := (List.range n).map fun i => mkApp4 (mkConst ``List.getD [0]) β l (mkNatLit i) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0))
    let L ← mkListLit β els
    lists := lists.push (l, L, ← mkExpectedTypeHint (← mkAppM ``list_lit #[← mkExpectedTypeHint d.toExpr (← mkEq a (mkNatLit n))]) (← mkEq l L))
  unless inGoal do return none
  -- `ty` with the lists written out, and the proof that nothing changed
  let rewrite (ty : Expr) : MetaM (Option (Expr × Expr)) := do
    let mut cur := ty
    let mut pr : Option Expr := none
    for (l, L, h) in lists do
      let some F ← wholeList cur l | continue
      let new := (mkApp F L).headBeta
      let h := mkExpectedPropHint (← mkCongrArg F h) (← mkEq cur new)
      pr := some (← match pr with | some p => mkEqTrans p h | none => pure h)
      cur := new
    return pr.map (cur, ·)
  let mut cur := g
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless ← isProp t do continue
    if t.isAppOf ``Env.Ok then continue
    let some (new, h) ← rewrite t | continue
    let (h', cur') ← (← cur.assert `hl new (← mkEqMP h d.toExpr)).intro1P
    cur ← (do try cur'.clear d.fvarId catch _ => return cur' : MetaM MVarId)
    out := out.push h'
  cur ← cur.withContext do
    let ty ← instantiateMVars (← cur.getType)
    let some (new, h) ← rewrite ty | return cur
    let m ← mkFreshExprSyntheticOpaqueMVar new
    cur.assign (← mkEqMPR h m)
    return m.mvarId!
  return some (cur, out)

/-- Facts `∀ x < k, P x` about explicit lists, once for each `x`. -/
def allBelow (g : MVarId) : MetaM (MVarId × Array FVarId) := g.withContext do
  let mut g := g
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let .forallE _ (.const ``Nat _) (.forallE _ c p _) _ ← instantiateMVars d.type | continue
    let (``LT.lt, #[_, _, .bvar 0, k]) := c.getAppFnArgs | continue
    let some k := natLit? k | continue
    if k > 64 || p.hasLooseBVar 0 || (p.find? (·.isAppOf ``List.cons)).isNone then continue
    for i in [0:k] do
      let h := mkApp2 d.toExpr (mkNatLit i) (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit (i + 1)) (mkNatLit k) (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)))
      let (h', g') ← (← g.assert `hx ((p.lowerLooseBVars 1 1).instantiate1 (mkNatLit i)) h).intro1P
      g := g'
      out := out.push h'
    g ← try g.clear d.fvarId catch _ => pure g
  return (g, out)

/-- A use of a recursive definition at a record number that is a literal, or is one by a fact: with the literal. -/
def atLiteral? (r : RecFact) : MetaM (Option Expr) := do
  let fuel := (← fuelPos? r.fn).getD r.args.size
  if r.args.zipIdx.any fun (a, i) => i != fuel && (natLit? a).isSome then return some (mkFVar r.h)
  for a in r.args do
    unless a.isAppOfArity ``BitVec.toNat 2 do continue
    let k := a.appArg!
    if (wordLit? k).isSome then return some (mkFVar r.h)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let some (_, x, v) := (← instantiateMVars d.type).eq? | continue
      unless (wordLit? v).isSome && x.getAppFn == k.getAppFn do continue
      -- numerals may be written in two ways
      unless x == k || (← withReducibleAndInstances (isDefEq x k)) do continue
      let ty ← instantiateMVars (← r.h.getType)
      let f ← withLocalDeclD `x (← inferType k) fun y => mkLambdaFVars #[y] (ty.replace fun t => if t == k then some y else none)
      return some (← mkExpectedTypeHint (← mkEqMP (← mkCongrArg f d.toExpr) (mkFVar r.h)) (f.beta #[v]))
  return none

/-- At the return address: what is known about recursive definitions, as facts with names of their own for `simp`. Where the list
of a record that doesn't exist still counts, its definition is unfolded, which can take cases on the fuel. -/
partial def recAnswers (g : MVarId) (fuel : Nat := 24) : X (List (MVarId × Array Name)) := do
  let (known, _) ← g.withContext (answered.run #[])
  let next? ← g.withContext do
    for r in ← recFacts do
      if fuel == 0 then break
      unless r.list.isFVar do continue
      let lit := (((← fuelPos? r.fn).bind (r.args[·]?)).bind natLit?).isSome
      unless lit || known.any (fun (a, _, _) => a.containsFVar r.list.fvarId!) do continue
      let some h ← atLiteral? r | continue
      -- the fuel, if it is a variable
      let mut v? : Option FVarId := none
      if !lit then
        for a in r.args do if a.isFVar then if (← inferType a).isConstOf ``Nat then v? := some a.fvarId!
      return some (r, h, v?)
    return none
  if let some (r, h, v?) := next? then
    let (_, g) ← (← g.assert `hrec (← g.withContext do instantiateMVars (← inferType h)) h).intro1P
    -- a fact with the literal fuel of the contract stays: the postcondition may name the definition itself, not its list
    let g ← if v?.isSome then (try g.clear r.h catch _ => pure g) else pure g
    let gs ← match v? with
      | none => pure [g]
      | some v => do
        let ss ← g.cases v
        pure (ss.toList.map (·.mvarId))
    let mut out := []
    for g in gs do
      let r? ← g.withContext do
        let some d := (← getLCtx).findFromUserName? `hrec | return none
        return (← recFacts).find? (·.h == d.fvarId)
      let some r := r? | out := out ++ [(g, #[])]; continue
      for g in ← openRec g r do
        if let some h := (← g.withContext (refuteFacts.run #[])).1 then
          g.withContext do g.assign (← mkFalseElim (← g.getType) h)
          continue
        out := out ++ (← recAnswers g (fuel - 1))
    return out
  let mut g := g
  let mut names := #[]
  for (r, k) in (← g.withContext recFacts).zipIdx do
    let n := Name.mkSimple s!"hrec{k}"
    g := (← (← g.assert n (← g.withContext (r.h.getType)) (mkFVar r.h)).intro n).2
    names := names.push n
  for ((a, b, h), k) in known.zipIdx do
    let n := Name.mkSimple s!"hanswer{k}"
    g := (← (← g.assert n (← g.withContext (mkEq b a)) (← g.withContext (mkEqSymm h))).intro n).2
    names := names.push n
  return [(g, names)]

/-- The number of list cells in a term, up to `max`. -/
partial def listCount (e : Expr) (max : Nat) : Nat := Id.run do
  let mut n := 0
  let mut todo := #[e]
  while !todo.isEmpty && n < max do
    let e := todo.back!; todo := todo.pop
    match e with
    | .app f a =>
      if e.isAppOfArity ``List.cons 3 then n := n + 1
      todo := (todo.push f).push a
    | .lam _ _ b _ => todo := todo.push b
    | .letE _ _ v b _ => todo := (todo.push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return n

/-- Goal at the return address: result, contract, unchanged regions. -/
elab "a64_post" : tactic => do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  let qa := w.Q.getAppArgs
  let cE := qa[2]!
  let imgV ← getConstInfoDefn qa[0]!.constName!
  let nd := (listElems imgV.value.getAppArgs[3]!).size
  let v ← getConstInfoDefn cE.constName!
  let defs ← ownDefs v.value.getAppArgs[1]!.constName!
  let ids := (#[cE.constName!] ++ defs).map fun n => mkIdent n
  -- lists with 256 elements or more in all, in the contract's own definitions
  let cells ← defs.foldlM (init := 0) fun k n => do
    let some v := (← getConstInfo n).value? | return k
    return k + listCount v 256
  let longList := cells ≥ 256
  -- explicit outputs
  let ((outs, ho), (ret, hr), hs) ← g.withContext do
    let hE ← findOk w.E
    let cx ← unsafe mkCx (← inferType hE).getAppArgs[1]!
    let act : X ((Expr × Expr) × (Expr × Expr) × Expr) := do
      let vals := valuesOf w.r w.f w.C
      let sig := qa[1]!
      let sigD ← delta? sig
      let sigV ← whnfCore (sigD.getD sig)
      let res := sigV.getAppArgs[1]!
      let y0 : Y ((Expr × Expr) × Expr) := do
        let hr ← evS w (mkApp2 (mkConst ``resR) res w.r)
        let a := w.r.getAppArgs; let b := qa[5]!.getAppArgs
        let mut hs := #[]
        for k in [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31] do
          if a[k]! == b[k]! then hs := hs.push (← mkEqRefl a[k]!)
          else
            let r ← sv a[k]!
            if r.expr == b[k]! then hs := hs.push (← r.getProof)
            else
              let some h ← omegaProve (← mkEq (← mkAppM ``BitVec.toNat #[a[k]!]) (← mkAppM ``BitVec.toNat #[b[k]!])) | throwError "r{k} is not restored: {a[k]!}"
              hs := hs.push (← mkAppM ``BitVec.eq_of_toNat_eq #[h])
        return (hr, mkAppN (mkConst ``saved_of) (a ++ b ++ hs))
      let ((hr, hs), _) ← y0.run #[]
      let ms := (listElems w.C).toList.drop (nd + 1)
      let bs := (listElems qa[4]!).toList
      let byteL ← mkAppM ``List #[mkApp (mkConst ``BitVec) (mkNatLit 8)]
      let mut ls ← mkListLit byteL []
      let mut h := mkConst ``outs_nil
      for (m, b) in (ms.zip bs).reverse do
        let len ← mkAppM ``List.length #[b]
        let n := match listLen? b with | some k => mkNatLit k | none => len
        let (l, h1?) ← outList vals n m
        let h1 ← match h1? with | some q => pure q | none => mkEqRefl l
        let hn ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq len n)
        h ← mkAppM ``outs_cons #[hn, h1, h]
        ls ← mkAppM ``List.cons #[l, ls]
      return ((ls, h), hr, hs)
    act.run cx |>.run' {}
  let (g', _) ← g.withContext do
    let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 w.Q w.r w.C)
    g.assign (← mkNamed ``WP.done [(`E, w.E), (`G, w.G), (`r, w.r), (`f, w.f), (`C, w.C), (`Q, w.Q), (`h, m)])
    return (m.mvarId!, ())
  replaceMainGoal [g']
  let hoS ← g'.withContext <| Term.exprToSyntax ho
  let outsS ← g'.withContext <| Term.exprToSyntax outs
  let hrS ← g'.withContext <| Term.exprToSyntax hr
  let retS ← g'.withContext <| Term.exprToSyntax ret
  let hsS ← g'.withContext <| Term.exprToSyntax hs
  evalTactic (← `(tactic| refine post_of (k := $(quote nd)) (ret := $retS) (outs := $outsS) $hsS rfl $hrS $hoS ?_ ?_))
  let gs ← getUnsolvedGoals
  let mut left := []
  for (g, i) in gs.zipIdx do
    setGoals [g]
    if i == 0 then
      evalTactic (← `(tactic| (first | exact True.intro | (simp only [roOk, List.drop_succ_cons, List.drop_zero, List.length_nil, List.length_cons, forall_const, reduceCtorEq, false_implies, Mm.get, implies_true, and_true, Nat.zero_add, Bool.true_eq_false]))))
    left := left ++ (← getUnsolvedGoals)
  setGoals left
  let mut rest := []
  -- recursive definitions that stay as they are: what is known about them comes as facts
  let folded := !(← foldedDefs.get).isEmpty
  let todo ← if !folded then pure ((← getGoals).map (·, ids)) else do
    let flat ← defs.filterM fun n => return !(← isRecursive n)
    (← getGoals).flatMapM fun g => do
      let cx ← g.withContext do unsafe mkCx (← inferType (← findOk w.E)).getAppArgs[1]!
      let gs ← ((recAnswers g).run cx).run' {}
      return gs.map fun (g, names) => (g, (#[cE.constName!] ++ flat ++ names).map fun n => mkIdent n)
  for (g, ids) in todo do
    a64Log fun _ => return s!"post goal {← ppGoal g}"
    setGoals [g]
    -- about few input bits: evaluated as it stands, what the contract computes is not unfolded into one term
    let vs := (collectFVars {} (← instantiateMVars (← g.getType))).fvarIds
    -- the bits of a word that the facts leave open count, not its type
    let small ← g.withContext smallBounds
    let ws ← g.withContext <| vs.mapM fun v => do return min ((tyWidth? (← whnfR (← v.getType))).getD 1000) (small.getD (mkFVar v) 1000)
    let n := ws.foldl (· + ·) 0
    if !folded && n > 0 && n ≤ 24 then if ← byTruth g then continue
    -- an input beyond every literal that the contract compares it with: the contract is evaluated as it stands, with bounds
    if !folded then if ← (g.withContext do
        let hyps := (← getLCtx).foldl (init := #[]) fun (a : Array Expr) d => if d.isImplementationDetail then a else a.push d.toExpr
        let hyps ← hyps.filterM fun h => do isProp (← inferType h)
        match ← boundsDecide (← instantiateMVars (← g.getType)) hyps with
        | some (true, h) => g.assign h; return true
        | _ =>
          -- the same for the numbers inside a result that is not a condition itself, as a list of bytes
          -- only for a contract with a long list: unfolding that list into one term is what the old way would do next
          unless longList do return false
          let ty ← instantiateMVars (← g.getType)
          if let some h ← withDeep (decidedCases ty hyps (boundsProve · hyps)) then g.assign h; return true
          -- a value from a table at an index of many bits, and a number that the contract computes: equal, then one small number
          if let some h ← withDeep (decidedCases ty hyps (cutProve · hyps (boundOf small))) then g.assign h; return true
          let some h ← withDeep (decidedCases ty hyps (cutProve · hyps (boundOf small)) (nats := true)) | return false
          g.assign h; return true : MetaM Bool) then continue
    let simpPost : TacticM Unit := do evalTactic (← postSimp ids)
    let simpAt (h : Option Term) : TacticM Unit := do
      let some h := h | return
      evalTactic (← `(tactic| simp (maxSteps := 2000000) [-Int.natCast_shiftRight, -BitVec.toInt_setWidth, -BitVec.toInt_srem, -BitVec.toInt_add, -BitVec.toInt_sub, -BitVec.toInt_ushiftRight, -BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, -BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -BitVec.toNat_and, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_not, -BitVec.toNat_shiftLeft, -BitVec.toNat_ushiftRight, -BitVec.toNat_add, -BitVec.toNat_sub, -BitVec.toNat_neg, -BitVec.toNat_mul, -BitVec.extractLsb'_toNat, magicShr, magicExt, quotWidth, iteStep, linAdd, linSub, litFirst, msbLit, joinOr, joinExt, lowMask, extApp, setApp, shrApp, appDiv, appMod, appShr, wireOr, wireAnd, wireApp, wireShl, wireShr, wireRor, wireExt, wireSet, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, slice, le] at $h:term))
    try simpPost
    catch ex =>
      a64Log fun _ => return s!"post: {← ex.toMessageData.toString}"
      throw ex
    -- a region that the contract reads as a whole
    if let [g] ← getGoals then
      if let some (g, hs) ← explicitLists g then
        setGoals [g]
        for h in hs do
          if (← getGoals).isEmpty then break
          let hS ← (← getMainGoal).withContext <| Lean.Elab.Term.exprToSyntax (mkFVar h)
          try simpAt (some hS) catch _ => pure ()
        unless (← getGoals).isEmpty do
          let (g, hs) ← allBelow (← getMainGoal)
          replaceMainGoal [g]
          for h in hs do
            if (← getGoals).isEmpty then break
            let hS ← (← getMainGoal).withContext <| Lean.Elab.Term.exprToSyntax (mkFVar h)
            try simpAt (some hS) catch _ => pure ()
        unless (← getGoals).isEmpty do evalTactic (← `(tactic| a64_facts))
        unless (← getGoals).isEmpty do try simpPost catch _ => pure ()
    rest := rest ++ (← getGoals)
  setGoals rest

/-- Four bytes that are the digits of a sum, as one word. -/
theorem le4_more (b0 b1 b2 b3 : Byte) (r : Nat) : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * r))) =
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).toNat + 4294967296 * r := by
  have := tn_app (b3 ++ b2 ++ b1) b0; have := tn_app (b3 ++ b2) b1; have := tn_app b3 b2
  simp only [Nat.reducePow] at *; omega
theorem le4_end (b0 b1 b2 b3 : Byte) : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) =
    (b3 ++ b2 ++ b1 ++ b0 : BitVec 32).toNat := by
  have := tn_app (b3 ++ b2 ++ b1) b0; have := tn_app (b3 ++ b2) b1; have := tn_app b3 b2
  simp only [Nat.reducePow] at *; omega

theorem ext_hi_half (v : BitVec 128) (o : Nat) (h : Nat.ble (o + 8) 64 = true) : v.extractLsb' (64 + o) 8 = (v.extractLsb' 64 64).extractLsb' o 8 := by
  have := Nat.le_of_ble_eq_true h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  simp only [show o + i < 64 by omega, decide_true, Bool.true_and, Nat.add_assoc]
theorem tn_app8 {n : Nat} (hi : BitVec n) (b : Byte) : (hi ++ b).toNat = 256 * hi.toNat + b.toNat := by rw [tn_app, Nat.mul_comm]
theorem le8_end (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) :
    b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))) =
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64).toNat := by
  rw [show (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64).toNat = _ from tn_app8 (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1) b0,
    tn_app8, tn_app8, tn_app8, tn_app8, tn_app8, tn_app8]; omega
theorem le8_more (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) (r : Nat) :
    b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * (b7.toNat + 256 * r))))))) =
    (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0 : BitVec 64).toNat + 18446744073709551616 * r := by
  rw [← le8_end]; omega

/-- Number of bytes that a word is put together from. -/
partial def bytesIn (e : Expr) : Option Nat :=
  let isB (e : Expr) : Bool := (e.isFVar || e.isAppOf ``List.getD)
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, d]) => if isB d then (bytesIn a).map (· + 1) else none
  | _ => if isB e then some 1 else none

/-- The same bytes with their widths as literals. -/
partial def plainBytes (e : Expr) : Expr :=
  match bytesIn e, e.getAppFnArgs with
  | some n, (``HAppend.hAppend, #[_, _, _, _, a, d]) => if n ≥ 2 then bvAppend (8 * (n - 1)) 8 (plainBytes a) d else e
  | _, _ => e

/-- `omegaProve` after groups of four or eight bytes were replaced by words, if the bytes do not occur alone. -/
def omegaWords (p : Expr) : Y (Option Expr) := do
  -- `x` as `b.toNat + 256 * r`
  let digit (x : Expr) : Option (Expr × Expr) :=
    match x.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, m]) =>
      match a.getAppFnArgs, m.getAppFnArgs with
      | (``BitVec.toNat, #[w, b]), (``HMul.hMul, #[_, _, _, _, k, r]) => if w.nat? == some 8 && k.nat? == some 256 then some (b, r) else none
      | _, _ => none
    | _ => none
  let last (x : Expr) : Option Expr := match x.getAppFnArgs with
    | (``BitVec.toNat, #[w, b]) => if w.nat? == some 8 then some b else none
    | _ => none
  let fold8? (x : Expr) : Option Expr := do
    let (b0, x) ← digit x; let (b1, x) ← digit x; let (b2, x) ← digit x; let (b3, x) ← digit x
    let (b4, x) ← digit x; let (b5, x) ← digit x; let (b6, x) ← digit x
    match digit x with
    | some (b7, r) => return mkAppN (mkConst ``le8_more) #[b0, b1, b2, b3, b4, b5, b6, b7, r]
    | none => return mkAppN (mkConst ``le8_end) #[b0, b1, b2, b3, b4, b5, b6, ← last x]
  let fold? (x : Expr) : Option Expr := fold8? x <|> do
    let (b0, x) ← digit x; let (b1, x) ← digit x; let (b2, x) ← digit x
    match digit x with
    | some (b3, r) => return mkAppN (mkConst ``le4_more) #[b0, b1, b2, b3, r]
    | none => return mkAppN (mkConst ``le4_end) #[b0, b1, b2, ← last x]
  let mut q := p
  let mut pr ← mkEqRefl p
  for _ in [0:20] do
    let some x := q.find? fun x => !x.hasLooseBVars && (fold? x).isSome | break
    let some h := fold? x | break
    let f ← withLocalDeclD `x (mkConst ``Nat) fun y => mkLambdaFVars #[y] (q.replace fun t => if t == x then some y else none)
    let h ← mkCongrArg f h
    let some (_, _, r) := (← instantiateMVars (← inferType h)).eq? | break
    let r := r.headBeta
    pr ← mkEqTrans pr (mkExpectedPropHint h (← mkEq q r))
    q := r
  q := q.replace fun e => if (bytesIn e).getD 0 ≥ 2 then some (plainBytes e) else none
  let group (e : Expr) : Bool := bytesIn e == some 8 || bytesIn e == some 4
  let rec go (e : Expr) (fuel : Nat) (k : Expr → Y (Option Expr)) : Y (Option Expr) := do
    match fuel, e.find? group with
    | fuel + 1, some w =>
      let ty ← inferType w
      withLocalDeclD `W ty fun x => do
        let sub (e : Expr) := e.replace fun t => if t == w then some x else none
        -- facts about the same word
        let mut hs := #[]
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let t ← instantiateMVars d.type
          if (t.find? (· == w)).isSome then if ← isProp t then hs := hs.push (sub t, d.toExpr)
        withLocalDeclsD (hs.map fun (t, _) => (`h, fun _ => pure t)) fun ys => do
          let some h ← go (sub e) fuel k | return none
          return some (mkAppN (mkApp (← mkLambdaFVars (#[x] ++ ys) h) w) (hs.map (·.2)))
    | _, _ => k e
  let some h ← go q 20 omegaProve | return none
  return some (mkApp4 (mkConst ``Eq.mpr [0]) p q pr (mkExpectedPropHint h q))

theorem all_getD {l : List Byte} {P : Byte → Prop} (h : ∀ x ∈ l, P x) (h0 : P 0) (i : Nat) : P (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge i l.length with h1 | h1
  · rw [List.getElem?_eq_getElem h1]; exact h _ (List.getElem_mem h1)
  · rw [List.getElem?_eq_none h1]; exact h0

/-- Decide which argument of `min` and `max` it is, write indexes as sums of numbers, and use facts about all elements of a list
for the elements that occur. -/
partial def prepare (g : MVarId) (fuel : Nat := 4) : X (Option MVarId) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let mut eqs : Array Expr := #[]
  let mut idx : Std.HashSet Expr := {}
  let mut seen : Std.HashSet Expr := {}
  let mut elems : Array Expr := #[]
  let mut todo := #[ty]
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    match e with
    | .app .. =>
      if seen.contains e then continue
      seen := seen.insert e
      if !e.hasLooseBVars then
        match e.getAppFnArgs with
        | (``List.length, #[_, l]) =>
          if l.isFVar then
            for d in ← getLCtx do
              if d.isImplementationDetail then continue
              let some (_, a, b) := d.type.eq? | continue
              if a.isAppOfArity ``List.length 2 && a.appArg! == l then
                let b ← instantiateMVars b
                if b.hasFVar || b.nat?.isSome then
                  if b.nat?.isSome then eqs := eqs.push (← mkExpectedTypeHint d.toExpr (← mkEq e b))
                else if let some k ← closedNat? b then eqs := eqs.push (← mkExpectedTypeHint d.toExpr (← mkEq e (mkNatLit k)))
        | (``Min.min, #[.const ``Nat _, _, a, b]) =>
          if a.nat?.isNone || b.nat?.isNone then
            if let some h := (← (omegaProve (leE a b)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.min_eq_left #[h])
            else if let some h := (← (omegaProve (leE b a)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.min_eq_right #[h])
        | (``Max.max, #[.const ``Nat _, _, a, b]) =>
          if a.nat?.isNone || b.nat?.isNone then
            if let some h := (← (omegaProve (leE a b)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.max_eq_right #[h])
            else if let some h := (← (omegaProve (leE b a)).run #[]).1 then eqs := eqs.push (← mkAppM ``Nat.max_eq_left #[h])
        | (``List.getD, #[_, l, i, _]) =>
          if let some k := natLit? i then
            -- an element of an explicit list
            let mut l := l
            for _ in [0:k] do if l.isAppOfArity ``List.cons 3 then l := l.appArg!
            if l.isAppOfArity ``List.cons 3 && k < 200 then
              let x := l.appFn!.appArg!
              if l != e.getAppArgs[1]! || k == 0 then
                eqs := eqs.push (← mkExpectedTypeHint (← mkEqRefl x) (← mkEq e x)); continue
          if let (``HAppend.hAppend, #[_, _, _, _, l1, l2]) := l.getAppFnArgs then
            let h ← mkAppM ``getD_append #[l1, l2, i]
            let some (_, _, r) := (← inferType h).eq? | continue
            eqs := eqs.push (← mkExpectedTypeHint h (← mkEq e r))
          unless elems.contains e do elems := elems.push e
          if (natLit? i).isNone && !idx.contains i then
            idx := idx.insert i
            if !i.hasFVar then
              if let some k ← closedNat? i then eqs := eqs.push (← mkExpectedTypeHint (← mkEqRefl i) (← mkEq i (mkNatLit k))); continue
            let i' ← plain i
            if i' != i then
              if let some h := (← (omegaProve (← mkEq i i')).run #[]).1 then eqs := eqs.push h
        | _ => pure ()
      todo := todo ++ e.getAppArgs
    | .lam _ d b _ | .forallE _ d b _ => todo := (todo.push d).push b
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  let mut g := g
  let mut new := false
  unless eqs.isEmpty do
    let mut ts : SimpTheorems := {}
    for h in eqs do ts ← ts.add (.stx `h .missing) #[] h
    let cx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
    let (g?, _) ← simpTarget g cx #[]
    let some g' := g? | return none
    new := true; g := g'
  g ← g.withContext do
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .forallE _ t (.forallE _ m p _) _ ← instantiateMVars d.type | continue
      unless t.isAppOf ``BitVec && m.isAppOf ``Membership.mem && !p.hasLooseBVar 0 do continue
      let P := Expr.lam `x t (p.lowerLooseBVars 1 1) .default
      for e in elems do
        unless (m.find? (· == e.getAppArgs[1]!)).isSome do continue
        let some h ← observing? (m := MetaM) do
          let h0 ← decideK (mkApp P (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0))).headBeta
          let h ← mkAppOptM ``all_getD #[some e.getAppArgs[1]!, some P, some d.toExpr, some h0, some e.getAppArgs[2]!]
          let q := (mkApp P e).headBeta
          mkExpectedTypeHint h q | continue
        let q ← inferType h
        if (← getLCtx).any fun d => d.type == q then continue
        if (← g.getDecl).lctx.any fun d => d.type == q then continue
        g := (← (← g.assert `hall q h).intro1P).2
    return g
  if new && fuel > 0 then prepare g (fuel - 1) else return some g
where
  /-- The number of a word as a sum of numbers, if it doesn't wrap. -/
  plain (i : Expr) : MetaM Expr := do
    let n2 (a b : Expr) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
      (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
    match i.getAppFnArgs with
    | (``BitVec.toNat, #[w, e]) =>
      let some wn := w.nat? | return i
      unless wn == 32 || wn == 64 do return i
      let (l, s) := (parseLin e).run {}
      let p := polyOf l s.atoms.size wn
      let mut out : Option Expr := none
      for (a, k) in s.atoms.zip (p.extract 1 p.size) do
        if k != 1 then return i
        let x := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit wn) a
        out := some (match out with | some o => n2 o x | none => x)
      let some o := out | return i
      if p[0]! == 0 then return o else if p[0]! < 2 ^ (wn - 1) then return n2 o (mkNatLit p[0]!) else return i
    | (``HMod.hMod, #[_, _, _, _, a, _]) => return a
    | _ => return i

/-- Lengths of lists that contracts build. -/
macro "a64_lengths" : tactic => `(tactic| try simp only [mout_length, splice_len, slice, flat_len, bytes_length, List.length_take, List.length_drop, List.length_map, List.length_range, List.length_reverse, List.length_append, List.length_cons, List.length_nil, List.length_replicate, List.length_zipWith, List.length_zip, List.length_mapIdx, List.length_zipIdx, List.length_set, List.length_modify, List.length_ofFn, List.length_dropLast])

theorem all_none' (F : Nat → Prop) (a : Nat) : ∀ j, a ≤ j ∧ j < a → F j := fun _ h => by omega
theorem all_next (F : Nat → Prop) (a b : Nat) (h : ∀ j, a ≤ j ∧ j < b → F j) (hb : F b) : ∀ j, a ≤ j ∧ j < b + 1 → F j := fun j hj => by
  by_cases e : j = b
  · subst e; exact hb
  · exact h j (by omega)
theorem all_use (F : Nat → Prop) (a b : Nat) (h : ∀ j, a ≤ j ∧ j < b → F j) (j : Nat) (hj : a ≤ j ∧ j < b) : F j := h j hj
theorem skip_in (a b o e j : Nat) (h : ¬ (a ≤ j ∧ j < b)) (h1 : Nat.ble a o = true) (h2 : Nat.ble e b = true) : ¬ (o ≤ j ∧ j < e) := by
  have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega

/-- A `simp` call by its context, which is made once for each name. The goal stays as it is where `simp` fails. -/
def simpWith (key : Name) (t : MetaM Syntax) (g : MVarId) : X (List MVarId) := g.withContext do
  let (c, procs) ← match (← get).ctxs[key]? with
    | some c => pure c
    | none =>
      let t ← t
      let r ← IO.mkRef none
      let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
      discard <| (Elab.Tactic.run m.mvarId! do
        let c ← Elab.Tactic.mkSimpContext t (eraseLocal := false)
        r.set (some (c.ctx, c.simprocs))).run'
      let some c ← r.get | throwError "simp context"
      modify fun s => { s with ctxs := s.ctxs.insert key c }
      pure c
  let saved ← Meta.saveState
  try
    let (g?, _) ← simpTarget g c procs
    return g?.toList
  catch _ => saved.restore; return [g]

/-- Close a goal about values. -/
partial def solveValue (g : MVarId) (depth : Nat := 0) : X Unit := do
  a64Log fun _ => return s!"{← IO.monoMsNow} value {depth} {((toString (← ppExpr (← instantiateMVars (← g.getType)))).replace "\n" " ").take 160}"
  let g ← (do let (_, g) ← g.intros; return g : MetaM MVarId)
  let some g ← g.withContext (do
    if depth > 0 && (← getLCtx).any fun d => !d.isImplementationDetail && d.type.isAppOfArity ``And 2 then splitFacts g else return some g) | return
  let ty0 ← instantiateMVars (← g.getType)
  if let some (_, a, b) := ty0.eq? then if a == b then return ← g.refl
  let some g ← (if ty0.isAppOf ``And || (ty0.find? fun e => e.isAppOf ``mout).isSome then pure (some g) else prepare g) | return
  g.withContext do
    let ty ← whnfR (← instantiateMVars (← g.getType))
    -- a condition that the facts decide, or that selects a list
    let c? : Option Expr := match findIte ty with
      -- not one inside what a loop has stored, which is a function of the index
      | some c => if c.hasLooseBVars && (ty.find? (·.isConstOf ``fill)).isSome then
          (ty.find? fun (t : Expr) => t.isAppOfArity ``ite 5 && !(t.getArg! 1).hasLooseBVars).map (fun (t : Expr) => t.getArg! 1) else some c
      | none => none
    if let some c := c? then
      if !c.hasLooseBVars && !c.hasExprMVar && !ty.isAppOf ``And then
        let viaFact (g : MVarId) (h : Expr) : X (Option MVarId) := g.withContext do
          -- as a rule for the condition itself: an equation `x = f x` would loop
          let hT ← instantiateMVars (← inferType h)
          let h ← if hT.isAppOf ``Eq && hT == c then mkEqTrue h else pure h
          let ts ← ({} : SimpTheorems).add (.stx `h .missing) #[] h
          let cx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
          let (g?, _) ← simpTarget g cx #[(← Simp.getSimprocs)]
          return g?
        let again (g' : MVarId) : X Unit := do
          if (← instantiateMVars (← g'.getType)) == ty then throwError "not solved: {← ppGoal g'}"
          solveValue g' depth
        match (← (decideP c).run #[]).1 with
        | .yes h => if let some g ← viaFact g h then again g
                    return
        | .no h => if let some g ← viaFact g h then again g
                   return
        | .open_ =>
          -- comparisons with literals that the bounds of the compared number decide
          let hyps := (← getLCtx).foldl (init := #[]) fun (a : Array Expr) d => if d.isImplementationDetail then a else a.push d.toExpr
          let hyps ← hyps.filterM fun h => do isProp (← inferType h)
          if let some (_, h) ← boundsDecide c hyps then
            if let some g ← viaFact g h then again g
            return
          if (ty.eq?.map (·.1.isAppOf ``List)).getD false && depth < 9 then
            let (s1, s2) ← g.byCases c `h
            for s in #[s1, s2] do
              if let some g ← viaFact s.mvarId (mkFVar s.fvarId) then solveValue g (depth + 1)
            return
    match ty.getAppFnArgs with
    | (``And, _) =>
      for g in ← g.constructor do solveValue g depth
      return
    | (``Eq, #[α, a, b]) =>
      if ← (do try withReducible g.refl; return true catch _ => return false : MetaM Bool) then return
      if α.isAppOf ``List then
        if (a.isAppOf ``mout || b.isAppOf ``mout) then
          let g ← if a.isAppOf ``mout then pure g else g.applySymm
          return ← solveMout g depth
        else if depth < 9 then
          let gs ← script g (← `(tactic| simp -failIfUnchanged [List.range, List.range.loop, bytes, splice, slice, -List.getD_eq_getElem?_getD, -BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, a64_val, extApp, setApp, shrApp, wireOr, wireAnd, wireApp, wireShl, wireShr, wireRor, wireExt, wireSet]))
          for g in gs do
            let new ← instantiateMVars (← g.getType)
            let done ← if new == ty && (a.isFVar || b.isFVar) then (do
                let saved ← Meta.saveState
                try solveList g depth; return true
                catch ex =>
                  a64Log fun _ => return s!"lists: {← ex.toMessageData.toString}"
                  saved.restore; return false : X Bool)
              else pure false
            unless done do solveValue g (depth + 1)
          return
    | _ => pure ()
    let ty ← instantiateMVars (← g.getType)
    if depth < 4 && (ty.find? fun t => t.isAppOfArity ``List.take 3 || t.isAppOf ``bytes || t.isAppOf ``List.reverse).isSome then
      let g' ← rwTake g
      let gs ← script g' (← `(tactic| simp -failIfUnchanged [bytes, le, -List.getD_eq_getElem?_getD, -BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, a64_val, extApp, setApp, shrApp, wireOr, wireAnd, wireApp, wireShl, wireShr, wireRor, wireExt, wireSet]))
      if let [g1] := gs then
        if (← instantiateMVars (← g1.getType)) == ty then
          -- the number of bytes is not a literal yet
          if let some gs ← splitFor g1 (.vars (← smallVars ty)) then
            for g in gs do solveValue (← clean g) (depth + 1)
            return
      for g in gs do solveValue g (depth + 1)
      return
    if let some (_, a, b) := ty.eq? then
      if (← widthOf? a).isSome then
        if let some h ← wireEq? a b then g.assign h; return
    if ← byTruth g then return
    if ← wordStep g then return
    let p ← (match ty.eq? with
      | some (α, a, b) => do
        let α ← whnfR α
        if α.isAppOf ``BitVec then mkEq (← mkAppM ``BitVec.toNat #[a]) (← mkAppM ``BitVec.toNat #[b]) else pure ty
      | none => pure ty : MetaM Expr)
    let (r, _) ← (omegaProve p).run #[]
    if let some h := r then
      if p == ty then g.assign h else g.assign (← mkAppM ``BitVec.eq_of_toNat_eq #[h])
      return
    if ← bitwise g then return
    if !ty.hasFVar then
      if let some h ← observing? (m := MetaM) (decideChecked ty) then g.assign h; return
    a64Log fun _ => return s!"open: {← ppGoal g}"
    -- one element of a list without its last one
    if depth < 9 && (ty.find? fun t => t.isAppOfArity ``List.getD 4 && !t.hasLooseBVars && (t.getArg! 1).isAppOf ``List.dropLast).isSome then
      for g in ← script g (← `(tactic| simp only [getD_dropLast])) do solveValue g (depth + 1)
      return
    -- the same byte of a list, by two names of its index
    if let some (_, a, b) := ty.eq? then
      if a.isAppOfArity ``List.getD 4 && b.isAppOfArity ``List.getD 4 && a.getArg! 1 == b.getArg! 1 then
        if let (some h, _) ← (sameIndex a b).run #[] then g.assign h; return
    if ty.isAppOfArity ``Not 1 && depth < 6 then
      if (← getLCtx).any fun d => !d.isImplementationDetail && (d.type.not?.map (·.isAppOfArity ``And 2)).getD false then
        let (_, g') ← g.intro `h
        return ← solveValue g' (depth + 1)
    -- a bitwise or of parts that depend on different inputs
    if (ty.find? fun t => t.isAppOfArity ``HOr.hOr 6 || t.isConstOf ``False).isSome then
      let gs ← script g (← `(tactic| try simp only [or_zero, or_zero', ext_or_zero, ext_or_zero', ext_or_one, ext_or_one', and_imp, not_and]))
      if let [g'] := gs then
        if (← instantiateMVars (← g'.getType)) == ty then
          if ty.isConstOf ``False && depth < 6 then
            for d in (← getLCtx).decls.toList.reduceOption.reverse do
              if d.isImplementationDetail then continue
              let some q := (← instantiateMVars d.type).not? | continue
              unless q.isAppOfArity ``And 2 do continue
              let m ← mkFreshExprSyntheticOpaqueMVar q
              g'.assign (mkApp d.toExpr m)
              return ← solveValue (← m.mvarId!.tryClear d.fvarId) (depth + 1)
        else return ← solveValue g' (depth + 1)
      else
        for g in gs do solveValue g (depth + 1)
        return
    if ty.isAppOfArity ``Or 2 then
      let (s1, s2) ← g.byCases ty.appFn!.appArg! `h
      s1.mvarId.assign (mkApp3 (mkConst ``Or.inl) ty.appFn!.appArg! ty.appArg! (mkFVar s1.fvarId))
      s2.mvarId.withContext do
        let m ← mkFreshExprSyntheticOpaqueMVar ty.appArg!
        s2.mvarId.assign (mkApp3 (mkConst ``Or.inr) ty.appFn!.appArg! ty.appArg! m)
        solveValue m.mvarId! depth
      return
    if depth > 0 then
      if let some h := (← refuteFacts.run #[]).1 then
        g.assign (← mkFalseElim (← g.getType) h)
        return
    -- enumeration
    let mut xs ← smallVars ty
    if xs.isEmpty then
      -- the words that index or select in the facts
      for d in ← getLCtx do
        if d.isImplementationDetail || !(← isProp d.type) then continue
        if (d.type.find? fun t => (t.isAppOfArity ``List.getD 4 && !(t.getAppArgs[2]!.nat?).isSome) || t.isAppOfArity ``ite 5).isSome then
          for x in ← smallVars d.type do unless xs.contains x do xs := xs.push x
    let ws ← xs.mapM fun x => do return ((← whnfR (← inferType x)).getAppArgs[0]!.nat?).getD 1000
    if ws.foldl (· + ·) 0 ≤ 16 && ws.size > 0 then
      let ok ← (do
        let saved ← Meta.saveState
        try
          let ty ← instantiateMVars (← g.getType)
          let fs := (collectFVars {} ty).fvarSet
          let mut hyps := #[]
          for d in ← getLCtx do
            if d.isImplementationDetail then continue
            if ← isProp d.type then
              let s := (collectFVars {} d.type).fvarIds
              if s.size > 0 && s.all (fs.contains ·) then hyps := hyps.push d.toExpr
          let vars := xs ++ hyps
          let ty' ← mkForallFVars vars ty
          if ty'.hasFVar then throwError "facts"
          g.assign (mkAppN (← decideChecked ty') vars)
          return true
        catch _ => saved.restore; return false : MetaM Bool)
      if ok then return
    -- a condition inside
    if depth < 9 then
      if let some c := findIte ty then
        if !c.hasLooseBVars then
          let (s1, s2) ← g.byCases c `h
          for s in #[s1, s2] do
            let hS ← s.mvarId.withContext do
              let h := mkFVar s.fvarId
              if (← instantiateMVars (← inferType h)).isAppOf ``Eq then mkEqTrue h else pure h
            let r ← s.mvarId.withContext do
              let ts ← ({} : SimpTheorems).add (.fvar s.fvarId) #[] hS
              let cx ← read
              let (g?, _) ← simpTarget s.mvarId (cx.sctx.setSimpTheorems (cx.sctx.simpTheorems.push ts)) cx.procs
              return g?
            if let some g := r then solveValue g (depth + 1)
          return
    if depth < 3 then
      if let some gs ← splitFor g (.vars xs) then
        for g in gs do solveValue (← clean g) (depth + 1)
        return
    if let some h := (← refuteFacts.run #[]).1 then
      g.assign (← mkFalseElim (← g.getType) h)
      return
    -- a fact about a value that is chosen by a condition
    if depth < 6 then
      for d in (← getLCtx).decls.toList.reduceOption.reverse do
        if d.isImplementationDetail || !(← isProp d.type) then continue
        let some c := inner? (← instantiateMVars d.type) | continue
        let (s1, s2) ← g.byCases c `h
        for s in #[s1, s2] do
          if let some g ← underFact s.mvarId s.fvarId c then solveValue g (depth + 1)
        return
    -- a small remainder under an operation on bits
    if depth < 6 then
      for t in (← instantiateMVars (← g.getType)) :: (← (← getLCtx).decls.toList.reduceOption.filterM fun d => return !d.isImplementationDetail && (← isProp d.type)).map (·.type) do
        let some (r, d) := smallMod? (← instantiateMVars t) | continue
        let some w ← widthOf? r | continue
        let mut rest := g
        for k in [0:d] do
          let (s1, s2) ← rest.byCases (← mkEq r (litW w k)) `h
          if let some g ← underFact s1.mvarId s1.fvarId r then solveValue g (depth + 1)
          rest := s2.mvarId
        rest.withContext do
          let some h := (← refuteFacts.run #[]).1 | throwError "remainder"
          rest.assign (← mkFalseElim (← rest.getType) h)
        return
    -- an inequation of two words that are equal bit by bit
    if ty.isConstOf ``False then
      for d in (← getLCtx).decls.toList.reduceOption.reverse.take 4 do
        let some q := (← instantiateMVars d.type).not? | continue
        unless q.isAppOfArity ``Eq 3 do continue
        let m ← mkFreshExprSyntheticOpaqueMVar q
        if ← bitwise m.mvarId! then
          g.assign (mkApp d.toExpr m)
          return
    -- one element of an explicit list at an unknown index: one condition for each element, so only when all else has failed
    if depth < 9 && (ty.find? fun t => t.isAppOfArity ``List.getD 4 && !t.hasLooseBVars && (t.getArg! 1).isAppOf ``List.cons && (natLit? (t.getArg! 2)).isNone).isSome then
      for g in ← script g (← `(tactic| simp only [getD_cons, getD_nil])) do solveValue g (depth + 1)
      return
    throwError "not solved: {← ppGoal g}"
where
  /-- A condition in a term that has no condition inside. -/
  inner? (e : Expr) : Option Expr :=
    (e.find? fun t => t.isAppOfArity ``ite 5 && !t.hasLooseBVars && !(t.getArg! 1).hasExprMVar && ((t.getArg! 1).find? (·.isAppOf ``ite)).isNone).map (·.getArg! 1)
  /-- `x % d` with a small `d` under an operation on bits. -/
  smallMod? (e : Expr) : Option (Expr × Nat) := do
    let isMod (t : Expr) : Option Nat := do
      let (``HMod.hMod, #[ty, _, _, _, _, d]) := t.getAppFnArgs | none
      let _ ← tyWidth? ty
      let d ← wordLit? d
      if 2 ≤ d && d ≤ 12 && !t.hasLooseBVars then some d else none
    let op ← e.find? fun t => [``HXor.hXor, ``HAnd.hAnd, ``HOr.hOr].any (t.isAppOfArity · 6) && (t.find? fun t => (isMod t).isSome).isSome
    let r ← op.find? fun t => (isMod t).isSome
    return (r, ← isMod r)
  /-- Use the new fact `h` in the facts that hold the condition `c`. -/
  underFact (g : MVarId) (h : FVarId) (c : Expr) : X (Option MVarId) := do
    let mut g := g
    for d in ← g.withContext getLCtx do
      if d.isImplementationDetail || d.fvarId == h then continue
      let r ← g.withContext do
        let t ← instantiateMVars d.type
        unless (t.find? (· == c)).isSome && (← isProp t) do return some g
        -- as a rule for the condition itself: an equation `x = f x` would loop
        let hp ← if (← instantiateMVars (← h.getType)) == c then mkEqTrue (mkFVar h) else pure (mkFVar h)
        let ts ← ({} : SimpTheorems).add (.fvar h) #[] hp
        let cx := (← read).sctx
        let (r, _) ← simp t (cx.setSimpTheorems (cx.simpTheorems.push ts)) (← read).procs
        return (← applySimpResultToLocalDecl g d.fvarId r false).map (·.2)
      let some g' := r | return none
      g := g'
    if ((← instantiateMVars (← g.getType)).find? (· == c)).isSome then
      let r ← g.withContext do
        let hp ← if (← instantiateMVars (← h.getType)) == c then mkEqTrue (mkFVar h) else pure (mkFVar h)
        let ts ← ({} : SimpTheorems).add (.fvar h) #[] hp
        let cx := (← read).sctx
        return (← simpTarget g (cx.setSimpTheorems (cx.simpTheorems.push ts)) (← read).procs).1
      return r
    return some g
  /-- A byte of a word against a digit of a number: the whole word is compared once. -/
  wordStep (g : MVarId) : X Bool := g.withContext do
    let some (_, l, r) := (← instantiateMVars (← g.getType)).eq? | return false
    let some (n, m) := (if r.isAppOfArity ``BitVec.ofNat 2 then some (r.appFn!.appArg!, r.appArg!) else none) | return false
    unless n.nat? == some 8 || n.rawNatLit? == some 8 do return false
    let (v, o, l', hl?) ← match l.getAppFnArgs with
      | (``BitVec.extractLsb', #[w, o, k, v]) =>
        let some ow := o.nat? | return false
        if (w.nat?.getD 0) < 32 || k.nat? != some 8 then return false
        if w.nat? == some 128 && ow ≥ 64 then
          -- the high half is a word of its own
          let h := mkApp3 (mkConst ``ext_hi_half) v (mkNatLit (ow - 64)) (← litLe (ow - 64 + 8) 64)
          let v' := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 128) (mkNatLit 64) (mkNatLit 64) v
          let l' := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 64) (mkNatLit (ow - 64)) (mkNatLit 8) v'
          pure (v', ow - 64, l', some (mkExpectedPropHint h (← mkEq l l')))
        else
        pure (v, ow, l, none)
      | (``BitVec.setWidth, #[w, _, v]) =>
        if (w.nat?.getD 0) < 32 then return false
        let h := mkApp2 (mkConst ``byte_low) w v
        pure (v, 0, ← eqRhs h, some h)
      | _ => return false
    let mut d := 1; let mut x := m; let mut ks : List Nat := []
    repeat
      let (``HDiv.hDiv, #[_, _, _, _, a, b]) := x.getAppFnArgs | break
      let some k := b.nat? | break
      d := d * k; x := a; ks := k :: ks
    let some wd ← widthOf? v | return false
    if d % 2 ^ o != 0 || o + 8 > wd then return false
    let d' := d / 2 ^ o
    let claim ← mkEq (← mkAppM ``BitVec.toNat #[v]) (← mkAppM ``HMod.hMod #[← mkAppM ``HDiv.hDiv #[x, mkNatLit d'], mkNatLit (2 ^ wd)])
    let h? ← match (← get).words[claim]? with
      | some h? => pure h?
      | none =>
        let (h?, _) ← (omegaWords claim).run #[]
        modify fun s => { s with words := s.words.insert claim h? }
        pure h?
    let some h := h? | return false
    let lctx ← getLCtx
    if (← instantiateMVars h).hasAnyFVar (fun f => (lctx.find? f).isNone) then return false
    let h ← mkAppM ``byte_of_word #[mkNatLit d', mkNatLit o, ← boolEqT (mkApp2 (mkConst ``Nat.beq) (mkNatLit d) (← mkAppM ``HMul.hMul #[mkNatLit d', ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit o]])), ← litLe (o + 8) wd, ← boolEqT (mkApp2 (mkConst ``Nat.beq) (mkNatLit (2 ^ wd)) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit wd])), h]
    -- `m = x / d`
    let natTy := mkConst ``Nat
    let divE (a : Expr) (k : Nat) : MetaM Expr := mkAppM ``HDiv.hDiv #[a, mkNatLit k]
    let mut cur := x; let mut pr := mkApp (mkConst ``div_one') x; let mut acc := 1
    for k in ks do  -- innermost first
      let f ← withLocalDeclD `y natTy fun y => do mkLambdaFVars #[y] (← divE y k)
      let h1 ← mkCongrArg f pr
      let h2 := mkApp3 (mkConst ``Nat.div_div_eq_div_mul) x (mkNatLit acc) (mkNatLit k)
      let next ← divE cur k
      pr := mkExpectedPropHint (← mkEqTrans h1 (mkExpectedPropHint h2 (← mkEq (← divE (← divE x acc) k) (← divE x (acc * k))))) (← mkEq next (← divE x (acc * k)))
      cur := next; acc := acc * k
    let f ← withLocalDeclD `y natTy fun y => do mkLambdaFVars #[y] (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) y)
    let h := mkExpectedPropHint h (← mkEq l' (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (← divE x d)))
    let h ← mkEqTrans h (← mkEqSymm (← mkCongrArg f pr))
    let h ← match hl? with | some hl => mkEqTrans hl h | none => pure h
    g.assign (mkExpectedPropHint h (← instantiateMVars (← g.getType)))
    return true
  numLit? (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> wordLit? e
  /-- Equal bit by bit, for goals with bit operations only. -/
  bitwise (g : MVarId) : X Bool := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (α, _, _) := ty.eq? | return false
    let some w := (← whnfR α).getAppArgs[0]?.bind natLit? | return false
    if !(← whnfR α).isAppOf ``BitVec || w > 64 then return false
    if (ty.find? fun t => [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Neg.neg, ``ite, ``Mem.read].any (t.isAppOf ·) && !(t.isAppOf ``HAdd.hAdd && t.getAppArgs[0]!.isConstOf ``Nat)).isSome then return false
    let saved ← Meta.saveState
    try
      let [g] ← g.apply (mkConst ``BitVec.eq_of_getLsbD_eq) | throwError "bits"
      let (i, g) ← g.intro `i
      let (hi, g) ← g.intro `hi
      let mut g := g
      for k in [0:w] do
        let (s1, s2) ← g.withContext do g.byCases (← mkEq (mkFVar i) (mkNatLit k)) `hk
        let g1 ← subst s1.mvarId s1.fvarId
        let gs ← script g1 (← `(tactic| simp [-BitVec.getLsbD_eq_getElem, bitApp, bitLit, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, Bool.and_comm, Bool.or_comm, Bool.xor_comm, Bool.and_left_comm, Bool.or_left_comm, Bool.xor_left_comm]))
        unless gs.isEmpty do throwError "bit {k}"
        g := s2.mvarId
      g.withContext do
        let some h := (← (omegaProve (mkConst ``False)).run #[]).1 | throwError "bits"
        let _ := hi
        g.assign (← mkFalseElim (← g.getType) h)
      return true
    catch _ => saved.restore; return false
  clean (g : MVarId) : X MVarId := do
    let c ← read
    let (g?, _) ← simpTarget g c.sctx c.procs
    match g? with
    | some g => return g
    | none => return (← mkFreshExprMVar (mkConst ``True)).mvarId!
  /-- Run a tactic script on one goal. -/
  script (g : MVarId) (t : Syntax) : MetaM (List MVarId) := do
    let (gs, _) ← Elab.runTactic g t
    return gs
  /-- Resolve `(splice l off new).getD j 0` once the new bytes are known to fit. -/
  rwSplice (g : MVarId) : X MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some t := ty.find? fun t => t.isAppOfArity ``List.getD 4 && t.getAppArgs[1]!.isAppOfArity ``splice 3 && !t.hasLooseBVars | return g
    let #[l, off, new] := t.getAppArgs[1]!.getAppArgs | return g
    let p ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, ← mkAppM ``List.length #[new]], ← mkAppM ``List.length #[l]]
    let m ← mkFreshExprMVar p
    let gs ← script m.mvarId! (← `(tactic| a64_lengths))
    for g in gs do
      let (r, _) ← (omegaProve (← g.getType)).run #[]
      let some h := r | throwError "bytes do not fit {p}"
      g.assign h
    let h ← mkAppM ``getD_splice #[← instantiateMVars m, t.getAppArgs[2]!]
    let r ← g.rewrite ty h
    let g ← g.replaceTargetEq r.eNew r.eqProof
    rwSplice g
  /-- Name the bytes of `take k l` for a literal `k` that fits. -/
  rwTake (g : MVarId) : X MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some t := ty.find? fun t => t.isAppOfArity ``List.take 3 && (natLit? t.getAppArgs[1]!).isSome && !t.hasLooseBVars && t.getAppArgs[0]!.isAppOf ``BitVec | return g
    let l := t.appArg!
    if l.isAppOf ``List.cons then return g
    let p ← mkAppM ``LE.le #[t.getAppArgs[1]!, ← mkAppM ``List.length #[l]]
    let m ← mkFreshExprMVar p
    let gs ← script m.mvarId! (← `(tactic| (try simp only [splice_len, slice, bytes_length, List.length_take, List.length_drop, List.length_reverse, List.length_append, List.length_cons, List.length_nil])))
    for g in gs do
      let (r, _) ← (omegaProve (← g.getType)).run #[]
      let some h := r | return g
      g.assign h
    let h ← mkAppM ``take_getD #[← instantiateMVars m]
    let r ← g.rewrite ty h
    let g ← g.replaceTargetEq r.eNew r.eqProof
    let gs ← script g (← `(tactic| simp only [List.range, List.range.loop, List.map_cons, List.map_nil, getD_drop, Nat.reduceAdd, Nat.add_zero]))
    match gs with
    | [g] => rwTake g
    | _ => return g
  /-- Regions that were written out element by element, as regions again. -/
  foldLists (g : MVarId) : MetaM MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    if (ty.find? (·.isAppOfArity ``List.cons 3)).isNone then return g
    let mut cur := ty
    let mut pr : Option Expr := none
    for (l, n, h) in (← knownLengths).toList do
      if n == 0 || n > 64 then continue
      let β := mkApp (mkConst ``BitVec) (mkNatLit 8)
      let L ← mkListLit β ((List.range n).map fun i => mkApp4 (mkConst ``List.getD [0]) β l (mkNatLit i) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)))
      if (cur.find? (· == L)).isNone then continue
      let F ← withLocalDeclD `x (← inferType l) fun x => mkLambdaFVars #[x] (cur.replace fun t => if t == L then some x else none)
      let h ← mkExpectedTypeHint (← mkAppM ``list_lit #[← mkExpectedTypeHint h (← mkEq (← mkAppM ``List.length #[l]) (mkNatLit n))]) (← mkEq l L)
      let new := (mkApp F l).headBeta
      let h := mkExpectedPropHint (← mkCongrArg F (← mkEqSymm h)) (← mkEq cur new)
      pr := some (← match pr with | some p => mkEqTrans p h | none => pure h)
      cur := new
    match pr with
    | none => return g
    | some h => g.replaceTargetEq cur h
  solveMout (g : MVarId) (depth : Nat) : X Unit := do
    let g ← foldLists g
    let some (_, a, rhs) := (← instantiateMVars (← g.getType)).eq? | throwError "region"
    let m := a.appArg!
    let known ← g.withContext knownLengths
    let gs ← g.apply (mkConst ``mout_eq)
    let [g1, g2] := gs | throwError "mout_eq"
    for g in ← script g1 (← `(tactic| a64_lengths)) do
      g.withContext do
        let (r, _) ← (omegaProve (← g.getType)).run #[]
        let some h := r | throwError "length {← ppGoal g}"
        g.assign h
    let (j, g2) ← g2.intro `j
    let (hj, g2) ← g2.intro `hj
    -- offsets that were written
    let mut offs : Array Nat := #[]
    let mut c := m
    while c.isAppOfArity ``Mm.wr 4 do
      let #[o, s, _, c'] := c.getAppArgs | break
      let some o := natLit? o | if hasFill m then break else throwError "store at an offset that is not known"
      for k in [0:(byteAt.szOf s).getD 0] do
        unless offs.contains (o + k) do offs := offs.push (o + k)
      c := c'
    let mut gr := g2
    -- the offsets as intervals
    let mut outside : Array (Nat × Nat × FVarId) := #[]
    let mut runs : Array (Nat × Nat) := #[]
    for o in offs.qsort (· < ·) do
      match runs.back? with
      | some (a, b) => if o == b then runs := runs.pop.push (a, b + 1) else runs := runs.push (o, o + 1)
      | none => runs := runs.push (o, o + 1)
    for (a, b) in runs do
      let (all, F) ← g2.withContext do
        let F ← mkLambdaFVars #[mkFVar j] (← mkForallFVars #[mkFVar hj] (← instantiateMVars (← g2.getType)))
        let mut all := mkApp2 (mkConst ``all_none') F (mkNatLit a)
        for o in [a:b] do
          let gm ← mkFreshExprSyntheticOpaqueMVar (F.beta #[mkNatLit o])
          let (_, g1) ← gm.mvarId!.intro `hj
          let g1? ← g1.withContext do
            let some (_, a, b) := (← instantiateMVars (← g1.getType)).eq? | throwError "byte"
            let (new, h) ← absEq (m := X) (valuesOf (mkConst ``Unit) (mkConst ``Unit) (← mkListLit (mkConst ``Mm) [m])) a fun sub _ => do
              let some v ← byteAt (sub m) o | throwError "byte {o}"
              return (v, ← mkEqRefl v)
            if let some (v, hv) := elemOf known rhs o then
              let r ← sv new; let r' ← sv v
              let hv := mkExpectedPropHint hv (← mkEq b v)
              let fin (mid : Expr) : MetaM Unit := do g1.assign (← mkEqTrans h (← mkEqTrans mid (← mkEqSymm hv)))
              if r.expr == r'.expr then
                fin (← mkEqTrans (← r.getProof) (← mkEqSymm (← r'.getProof)))
                return none
              let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq r.expr r'.expr)
              fin (← mkEqTrans (← r.getProof) (← mkEqTrans m (← mkEqSymm (← r'.getProof))))
              return some (m.mvarId!, true)
            let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq new b)
            g1.assign (← mkEqTrans h m)
            return some (m.mvarId!, false)
          if let some (g1, plain) := g1? then
            if plain then solveValue g1 depth else
            let g1 ← rwSplice g1
            let mut gs := [g1]
            gs ← gs.flatMapM fun g => simpWith `mout0 (`(tactic| simp only [getD_flat, flat_len])) g
            gs ← gs.flatMapM fun g => simpWith `mout1 (`(tactic| simp only [getD_append, getD_slice, getD_take, getD_drop, getD_replicate, getD_map_range, bytes_length, List.length_cons, List.length_nil, List.length_map, List.length_range, List.getD_cons_zero, List.getD_cons_succ, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, ↓reduceIte])) g
            gs ← gs.flatMapM fun g => simpWith `mout2 (`(tactic| simp [getD_append, getD_slice, getD_take, getD_drop, getD_bytes, getD_replicate, getD_map_range, a64_val, bytes, extApp, setApp, shrApp, List.getD_cons_zero, List.getD_cons_succ, -List.getD_eq_getElem?_getD])) g
            for g in gs do solveValue g depth
          all := mkAppN (mkConst ``all_next) #[F, mkNatLit a, mkNatLit o, all, ← instantiateMVars gm]
        return (all, F)
      let p ← gr.withContext <| return mkAnd (leE (mkNatLit a) (mkFVar j)) (← mkAppM ``LT.lt #[mkFVar j, mkNatLit b])
      let (s1, s2) ← gr.byCases p `hin
      s1.mvarId.withContext do
        s1.mvarId.assign (mkApp (mkAppN (mkConst ``all_use) #[F, mkNatLit a, mkNatLit b, all, mkFVar j, mkFVar s1.fvarId]) (mkFVar hj))
      gr := s2.mvarId
      outside := outside.push (a, b, s2.fvarId)
    gr ← rwSplice gr
    let mut c2 := m
    while c2.isAppOfArity ``Mm.wr 4 do
      let #[o, s, v, c'] := c2.getAppArgs | break
      let some o := natLit? o | break
      let n := (byteAt.szOf s).getD 0
      let g := gr
      gr ← g.withContext do
        let p := mkNot (mkAnd (← mkAppM ``LE.le #[mkNatLit o, mkFVar j]) (← mkAppM ``LT.lt #[mkFVar j, mkNatLit (o + n)]))
        let some (a, b, hin) := outside.find? fun (a, b, _) => a ≤ o && o + n ≤ b | throwError "offset"
        let le (x y : Nat) : MetaM Expr := return mkExpectedPropHint boolRfl (← mkEq (mkApp2 (mkConst ``Nat.ble) (mkNatLit x) (mkNatLit y)) (mkConst ``true))
        let h := mkExpectedPropHint (mkAppN (mkConst ``skip_in) #[mkNatLit a, mkNatLit b, mkNatLit o, mkNatLit (o + n), mkFVar j, mkFVar hin, ← le a o, ← le (o + n) b]) p
        let some (_, _, b) := (← instantiateMVars (← g.getType)).eq? | throwError "byte"
        let m ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkApp2 (mkConst ``Mm.get) c' (mkFVar j)) b)
        g.assign (← mkNamed ``get_skip [(`o, mkNatLit o), (`j, mkFVar j), (`s, s), (`v, v), (`m, c'), (`x, b), (`h, h), (`hx, m)])
        return m.mvarId!
      c2 := c'
    gr ← rwSplice gr
    if hasFill c2 then return ← solveFilled gr depth
    let gs ← script gr (← `(tactic| ((try simp only [Mm.get]); (try simp only [List.getD_cons_zero, List.getD_cons_succ, getD_flat, getD_append, getD_slice, getD_take, getD_drop, getD_map_range, List.length_reverse, bytes_length]); first | rfl | skip)))
    for g in gs do solveValue g depth

  /-- Lists of unknown length: the same length, and the same byte at every index. -/
  solveList (g : MVarId) (depth : Nat) : X Unit := do
    let [g1, g2] ← g.apply (mkConst ``getD_ext) | throwError "lists"
    for g in ← script g1 (← `(tactic| a64_lengths)) do
      g.withContext do
        let some h := (← (omegaProve (← g.getType)).run #[]).1 | throwError "length {← ppGoal g}"
        g.assign h
    let (_, g2) ← g2.introN 2 [`j, `hj]
    g2.withContext do
      if let some h := (← (omegaProve (mkConst ``False)).run #[]).1 then g2.assign (← mkFalseElim (← g2.getType) h)
      else solveFilled g2 depth
  /-- Byte `j` of contents that a loop has filled, for any `j`: it is in the filled part or not. -/
  solveFilled (g : MVarId) (depth : Nat) : X Unit := do
    let gs ← script g (← `(tactic| (simp only [Mm.get, fill, gen_one, Size.bytes, getD_flat, flat_len, getD_append, getD_slice, getD_take, getD_drop, getD_bytes,
      getD_replicate, getD_map_range, getD_map, getD_dropLast, getD_cons, getD_nil, List.length_dropLast, List.length_cons, List.length_nil, List.length_replicate, List.length_range, List.length_map, List.length_take, List.length_drop, List.length_append]; skip)))
    for g in gs do byCondition g depth
  byCondition (g : MVarId) (depth : Nat) (fuel : Nat := 64) : X Unit := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let c? := (ty.find? fun t => t.isAppOfArity ``ite 5 && !t.getAppArgs[1]!.hasLooseBVars).map (·.getAppArgs[1]!)
    let some c := c? | leaf g depth
    if fuel == 0 then throwError "not solved: {← ppGoal g}"
    let useFact (g : MVarId) (h : Expr) : X Unit := g.withContext do
      let ts ← ({} : SimpTheorems).add (.stx `h .missing) #[] h
      let cx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
      let (some g, _) ← simpTarget g cx #[← Simp.getSimprocs] | return
      byCondition g depth (fuel - 1)
    let known ← (decideP c).run #[]
    if let .no h := known.1 then return ← useFact g h
    -- inside one stored value: each of its bytes alone
    if let some (j, lo, hi) := span? c then
      let mut g := g
      for k in [lo:hi] do
        let (s1, s2) ← g.withContext do g.byCases (← mkEq j (mkNatLit k)) `hoff
        let g1 ← subst s1.mvarId s1.fvarId
        let gs ← script g1 (← `(tactic| (simp [getD_append, getD_slice, getD_take, getD_drop, getD_bytes, getD_replicate, a64_val, CC2Lean.bytes, extApp, setApp, shrApp, List.getD_cons_zero, List.getD_cons_succ, -List.getD_eq_getElem?_getD])))
        for g' in gs do byCondition g' depth (fuel - 1)
        g := s2.mvarId
      if let some h ← g.withContext do return (← (omegaProve (mkConst ``False)).run #[]).1 then
        return ← g.withContext do g.assign (← mkFalseElim (← g.getType) h)
      let some h ← g.withContext do return (← (omegaProve (mkNot c)).run #[]).1 | throwError "offsets"
      return ← useFact g (← g.withContext <| mkEqFalse h)
    match known.1 with
    | .yes h | .no h => useFact g h
    | .open_ =>
      let (s1, s2) ← g.byCases c `h
      useFact s1.mvarId (← s1.mvarId.withContext <| mkEqTrue (mkFVar s1.fvarId))
      useFact s2.mvarId (← s2.mvarId.withContext <| mkEqFalse (mkFVar s2.fvarId))
  /-- `lo ≤ j ∧ j < hi` for an unknown `j` and few values. -/
  span? (c : Expr) : Option (Expr × Nat × Nat) := do
    let (``And, #[a, b]) := c.getAppFnArgs | none
    let (``LE.le, #[_, _, lo, j]) := a.getAppFnArgs | none
    let (``LT.lt, #[_, _, j', hi]) := b.getAppFnArgs | none
    let lo ← natEval lo; let hi ← natEval hi
    guard (j.isFVar && j == j' && lo < hi && hi ≤ lo + 8)
    return (j, lo, hi)
  /-- An equation of bytes that may name the same elements by different indices. -/
  leaf (g : MVarId) (depth : Nat) : X Unit := do
    let g ← oneIndex (← clean g)
    g.withContext do
      if let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? then
        if let (some h, _) ← (sameIndex a b).run #[] then g.assign h; return
      solveValue g depth
  /-- Indices that are the same number are the same term, the shortest one. -/
  oneIndex (g : MVarId) : X MVarId := g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let mut idx : Array Expr := #[]
    let mut todo := #[ty]
    while !todo.isEmpty do
      let e := todo.back!; todo := todo.pop
      if let .app .. := e then
        if e.isAppOfArity ``List.getD 4 then
          let i := e.getAppArgs[2]!
          unless i.hasLooseBVars || (natLit? i).isSome || idx.contains i do idx := idx.push i
        todo := todo ++ e.getAppArgs
    -- a number that was made a word and read again
    let mut all := idx
    for i in idx do
      if i.isAppOfArity ``BitVec.toNat 2 && i.appArg!.isAppOfArity ``BitVec.ofNat 2 then
        let n := i.appArg!.appArg!
        unless all.contains n do all := all.push n
        if let (``HSub.hSub, #[_, _, _, _, a, _]) := n.getAppFnArgs then unless all.contains a do all := all.push a
    all := all.qsort fun a b => a.approxDepth < b.approxDepth || (a.approxDepth == b.approxDepth && Expr.lt a b)
    let mut g := g
    for i in idx do
      for k in all do
        if k == i then break
        let (some h, _) ← (omegaProve (natEq i k)).run #[] | continue
        let ty ← instantiateMVars (← g.getType)
        let f := Expr.lam `x (mkConst ``Nat) (← kabstract ty i) .default
        let m ← mkFreshExprSyntheticOpaqueMVar (f.beta #[k])
        g.assign (mkApp4 (mkConst ``Eq.mpr [0]) (f.beta #[i]) (f.beta #[k]) (mkExpectedPropHint (← mkCongrArg f h) (← mkEq (f.beta #[i]) (f.beta #[k]))) m)
        g := m.mvarId!; break
    return g
  /-- Equal terms up to numbers that are equal by linear arithmetic. -/
  sameIndex (a b : Expr) : Y (Option Expr) := do
    if a == b then return some (← mkEqRefl a)
    if a.hasLooseBVars || b.hasLooseBVars || !(a.isApp || b.isApp) then return none
    if (← inferType a).isConstOf ``Nat then return ← omegaProve (natEq a b)
    unless a.isApp && b.isApp && a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do return none
    let mut h ← mkEqRefl a.getAppFn
    for (x, y) in a.getAppArgs.zip b.getAppArgs do
      if x == y then h ← mkCongrFun h x
      else
        let some h' ← sameIndex x y | return none
        h ← mkCongr h h'
    return some h

elab "a64_solve" : tactic => do
  let gs ← getUnsolvedGoals
  for g in gs do
    g.withContext do
      let mut ok := none
      for d in ← getLCtx do
        if d.type.isAppOf ``Env.Ok then ok := some d.type.getAppArgs[1]!
      let some img := ok | throwError "no image"
      let cx ← unsafe mkCx img
      ((solveValue g).run cx).run' {}
  setGoals []

/-- One step, for debugging. -/
elab "a64_step" : tactic => do
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  g.withContext do
    let hE ← findOk w.E
    let cx ← unsafe mkCx (← inferType hE).getAppArgs[1]!
    let t0 ← IO.monoMsNow
    let (r, _) ← ((stepWP g w).run cx).run {}
    let t1 ← IO.monoMsNow
    IO.eprintln s!"{← ppExpr w.pc} {t1 - t0} ms"
    replaceMainGoal ((r.getD #[]).toList ++ (← getGoals).drop 1)

/-- An error is an error, not a `sorry`. -/
elab "a64_last" : tactic => withoutRecover do evalTactic (← `(tactic| (a64_post <;> a64_solve)))

/-- What `a64_run` does about loop summaries. -/
inductive RunMode where
  /-- unroll first, summaries if that fails -/
  | all
  /-- as `all`, but in the claim for any start data, once start data was read and unrolling has failed (not: was stopped, because a loop is
  too long to unroll), that is the end: see `startNote` -/
  | early
  /-- summaries from the start -/
  | summaries
  deriving BEq

/-- The end of the message of `prove_contract_early` when it has put off the run with summaries. `tools/prove` reads it. -/
def startNote : String := "start data was read as unknown bytes: the run with loop summaries is left to a later attempt"

def a64Run (mode : RunMode) : TacticM Unit := do
  -- a loop that follows links needs what the loops before it have stored for any number of iterations
  let mode := if (← foldedDefs.get).isEmpty then mode else .summaries
  let g ← getMainGoal
  let some w := wp? (noMData (← instantiateMVars (← g.getType))) | throwError "not a WP goal"
  g.withContext do
    let hE ← findOk w.E
    let imgE := (← inferType hE).getAppArgs[1]!
    let cx ← unsafe mkCx imgE
    let t0 ← IO.monoMsNow
    let finish (g : MVarId) : X Unit := do
     let gs ← (do
       -- the contract may ask for `x ^ n`, or for `n` bytes: `n` is known at the end of most paths
       let xs ← g.withContext exponents
       if xs.isEmpty then return #[g]
       return (← splitFor g (.vars xs)).getD #[g] : X (Array MVarId))
     let last (g : MVarId) : X Unit := do
      -- a path that was left open without a proof may be impossible
      if let some h := (← g.withContext (refuteFacts.run #[])).1 then
        return ← g.withContext do g.assign (← mkFalseElim (← g.getType) h)
      let (gs, _) ← Elab.runTactic g (← `(tactic| a64_last))
      unless gs.isEmpty do throwError "open goals"
     for g in gs do
      let saved ← Meta.saveState
      try last g catch ex =>
        -- the contract may read a region as a whole: then its length has to be a number
        let failed ← Meta.saveState
        saved.restore
        let xs ← g.withContext lengthWords
        let more ← if xs.isEmpty then pure none else splitFor g (.vars xs)
        match more with
        | some gs => for g in gs do last g
        | none => failed.restore; throw ex
    let saved ← Meta.saveState
    let anyData := ((← getLCtx).findFromUserName? `fD).isSome
    let again ← IO.mkRef (none : Option Nat)
    let run (cx : Cx) (s : ES) : TacticM (Unit × ES) := do
      let act (cx : Cx) : MetaM (Unit × ES) := ((runAll finish g).run cx).run s
      if s.summ then withChain cx.failed g fun c => act { cx with chain := some c } else act cx
    let failed ← IO.mkRef cx.failed
    -- from the start once more, after a run that failed with `ex`; the threads of that run stop at their next step
    let restart (note : String) (ex : Exception) (s : ES) : TacticM (Unit × ES) := do
      a64Log fun _ => return s!"{note}, since: {← ex.toMessageData.toString}"
      (← failed.get).modify (·.or (some ex))
      withSummaries.set s.summ
      -- summaries of the run that failed are not in the proof
      loopStat.modify fun s => { s with used := [] }
      saved.restore
      let cx ← unsafe mkCx imgE
      failed.set cx.failed
      run cx s
    -- the run as it was before the rule for later loops (`LoopLater.lean`)
    let unrollAll := restart "without loop summaries and without the rule for later loops"
    -- what follows a first run that failed with `ex`
    let next (ex : Exception) : TacticM (Unit × ES) := do
      -- an unknown number of iterations may be what is in the way: once more with loop summaries
      unless ← (anyLoop.run cx).run' {} do throw ex
      let summaries (ex : Exception) : TacticM (Unit × ES) := do
        again.set (some ((← IO.monoMsNow) - t0))
        restart "with loop summaries" ex { summ := true }
      if mode == .early && anyData && (← startRead.get) then
        -- The claim for any start data, and the run has read such data. If unrolling has failed, whatever it read is in the way of most paths,
        -- with summaries or without. The caller tries the claim with the start data of the image first, and this claim with summaries after
        -- that. A run that the rule for later loops stopped has not failed yet: it may still prove the claim without that rule, and the
        -- caller has no other attempt that unrolls. Nor has a run failed that `summaryDue` stopped, the first one or that second one: a loop
        -- is too long to unroll, so this claim needs its summaries whatever the start data is, and they follow at once.
        let next (ex : Exception) : TacticM (Unit × ES) := do
          if ← dueFired.get then summaries ex else throwError "{ex.toMessageData}\n{startNote}"
        if ← pure !(← dueFired.get) <&&> laterFired.get then
          try unrollAll ex { noLater := true } catch ex => next ex
        else next ex
      else
        try summaries ex catch ex => do
          -- Only the rule for later loops asked for summaries, and they did not work: unroll as before that rule.
          unless ← laterFired.get do throw ex
          unrollAll ex { noLater := true }
    -- Everything that comes before may have used a counter in memory (`LoopCell.lean`). If it did and failed, the goal may be one that only
    -- known counts settle: then all runs that there were before that shape follow, without it.
    let without (ex : Exception) : TacticM (Unit × ES) := do
      unless (← cellRun.get) || (← cellUsed.get) do throw ex
      cellOff.set true
      asked.set {}; resetLater
      let s : ES := { summ := mode == .summaries }
      try restart "without counters in memory" ex s catch ex =>
        if s.summ then throw ex else next ex
    let (_, st) ← if mode == .summaries then do
        withSummaries.set true
        try run cx { summ := true } catch ex => without ex
      else
        try run cx {} catch ex => do try next ex catch ex => without ex
    let ls ← loopStat.get
    -- a run that unrolls has none
    let used := if st.summ then ls.used.length else 0
    logInfo m!"loops: {used} summaries, {ls.trials} trial runs, at most {ls.opens} open conditions at one branch of a path"
    -- for a caller that wants to know how long the same run would take for another claim
    if let some ms ← again.get then logInfo m!"the run with loop summaries started after {ms} ms"
    let t1 ← IO.monoMsNow
    if (← IO.getEnv "A64STAT").isSome then
      IO.eprintln s!"steps {st.steps} splits {st.paths} omega {st.omegas} ms {t1 - t0}"
    replaceMainGoal []

elab "a64_run" : tactic => a64Run .all
elab "a64_run_early" : tactic => a64Run .early
elab "a64_run_summaries" : tactic => a64Run .summaries

/-- Proof of `MeetsContract image signature contract`, or of `MeetsContractAnyData ..`, without any input of its own. -/
macro "prove_contract" : tactic => `(tactic| (a64_shape; a64_init; a64_pre; a64_run))
/-- `prove_contract` for a caller that will try the claim with the start data of the image next: for `MeetsContractAnyData`, when
start data was read and unrolling has failed (also without the rule for later loops), the run with loop summaries does not follow. If a loop
is too long to unroll, the summaries follow at once, as in `prove_contract`. The
message then ends with `startNote`. -/
macro "prove_contract_early" : tactic => `(tactic| (a64_shape; a64_init; a64_pre; a64_run_early))
/-- `prove_contract` with loop summaries from the start: the run that `prove_contract_early` has put off. -/
macro "prove_contract_summaries" : tactic => `(tactic| (a64_shape; a64_init; a64_pre; a64_run_summaries))

end Arm64.Prove
