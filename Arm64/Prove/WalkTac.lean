import Arm64.Prove.LoopTac
import Arm64.Prove.Recursion
/-!
Loops that follow links (lemmas in `Recursion.lean`).

The precondition describes linked data by a recursive definition with fuel, `F .. fuel k = some l`. A loop whose registers depend on the
record number `k` is proved once, for every fuel, `k` and `l`, by induction on the fuel:
1. `openRec` unfolds `F` once. This gives the bytes of record `k`, that they are inside the region, and the same fact for the records it links to.
2. The iteration runs as any other code. At the next arrival at the head, the state must be the claim for one of those records (`closeWalk`).
3. What the postcondition asks about `l` (`observations`) is an equation of the claim: the answer for the rest is the answer for the whole.
Which registers and facts belong to the claim is guessed, and the guess gets smaller when an arrival does not fit (`Misfit`).
Only used where the precondition was opened with its recursive definitions as they stand.
-/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

def runScript (g : MVarId) (t : Syntax) : MetaM (List MVarId) := return (← Elab.runTactic g t).1

/-- A fact `F .. = some l`. -/
structure RecFact where
  h : FVarId
  fn : Name
  args : Array Expr
  list : Expr

def recFacts : MetaM (Array RecFact) := do
  let defs ← foldedDefs.get
  let mut out := #[]
  if defs.isEmpty then return out
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    let some fn := a.getAppFn.constName? | continue
    unless defs.contains fn && b.isAppOfArity ``Option.some 2 do continue
    out := out.push { h := d.fvarId, fn, args := a.getAppArgs, list := b.appArg! }
  return out

/-- Which argument is the fuel: the one that the definition is by recursion on. -/
def fuelPos? (fn : Name) : MetaM (Option Nat) := do
  if let some i ← getStructuralRecArgPos? fn then return some i
  return none

/-- The arguments that a recursive call changes, without the fuel: the record number. Others, the region or the number of records, stay. -/
def moving (fn : Name) : MetaM (Array Nat) := do
  let some eq ← getUnfoldEqnFor? fn (nonRec := true) | return #[]
  let fuel := (← fuelPos? fn).getD 1000
  forallTelescope (← inferType (← mkConstWithLevelParams eq)) fun _ ty => do
    let some (_, lhs, rhs) := ty.eq? | return #[]
    let args := lhs.getAppArgs
    let mut out := #[]
    for i in [0:args.size] do
      if i == fuel then continue
      let differs := (rhs.find? fun t => t.isAppOfArity fn args.size && t.getArg! i != args[i]!).isSome
      if differs then out := out.push i
    return out

def hasRec (e : Expr) : MetaM Bool := do
  let defs ← foldedDefs.get
  return (e.find? fun t => t.isConst && defs.contains t.constName!).isSome

/-- Take existence, conjunctions, equal options and equations with a variable apart. `none`: a contradiction. -/
partial def tidy (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then
      let #[s] ← g.cases d.fvarId | return g
      return ← tidy s.mvarId
    if ty.isConstOf ``True then
      if let some g ← observing? (g.clear d.fvarId) then return ← tidy g
    if ty.isConstOf ``False then
      g.assign (← mkFalseElim (← g.getType) d.toExpr); return none
    if let some (α, a, b) := ty.eq? then
      if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
        if let some g ← observing? (subst g d.fvarId) then return ← tidy g
      if α.isAppOfArity ``Option 1 then
        if a.isAppOf ``Option.none && b.isAppOf ``Option.some || a.isAppOf ``Option.some && b.isAppOf ``Option.none then
          if ← g.contradictionCore {} then return none
        if a.isAppOfArity ``Option.some 2 && b.isAppOfArity ``Option.some 2 then
          let h ← mkAppM ``Option.some.inj #[d.toExpr]
          let (_, g) ← (← g.assert `hlist (← mkEq a.appArg! b.appArg!) h).intro1P
          let g ← try g.clear d.fvarId catch _ => pure g
          return ← tidy g
  return some g

/-- `l.getD (o + i) 0 = x` and `o + n ≤ l.length` from a pattern on `slice l o n`. -/
partial def openSlices (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless a.isAppOfArity ``CC2Lean.slice 3 do continue
    let #[l, o, n] := a.getAppArgs | continue
    let (some k, some (_, xs)) := (natLit? n, b.listLit?) | continue
    unless k == xs.length && 0 < k do continue
    let β := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let h ← mkAppM ``slice_elems #[d.toExpr, ← mkExpectedTypeHint (← mkEqRefl n) (← mkEq n (← mkAppM ``List.length #[b])), ← mkDecideProof (ltE (mkNatLit 0) n)]
    let mut cur := g
    let (_, g') ← (← g.assert `hin (leE (nAdd o k) (← mkAppM ``List.length #[l])) (← mkExpectedTypeHint (← mkAppM ``And.left #[h]) (leE (nAdd o k) (← mkAppM ``List.length #[l])))).intro1P
    cur := g'
    let all ← mkAppM ``And.right #[h]
    for (x, i) in xs.zipIdx do
      let at_ := mkApp4 (mkConst ``List.getD [0]) β l (if i == 0 then o else nAdd o i) (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0))
      let t ← mkEq at_ x
      let hi := mkApp2 all (mkNatLit i) (← mkDecideProof (ltE (mkNatLit i) n))
      let (_, g') ← (← cur.assert `hbyte t (mkExpectedPropHint hi t)).intro1P
      cur := g'
    let g ← try cur.clear d.fvarId catch _ => pure cur
    let some g ← tidy g | throwError "slice"
    return ← openSlices g
  return g

/-- Facts of the context that `old` does not have, as propositions about numbers. -/
def plainFacts (g : MVarId) (old : LocalContext) : MetaM (Option MVarId) := do
  let mut g := g
  for d in ← g.withContext getLCtx do
    if d.isImplementationDetail || old.contains d.fvarId then continue
    unless ← g.withContext (isProp d.type) do continue
    let h ← g.withContext <| Term.exprToSyntax d.toExpr |>.run'
    let gs ← try runScript g (← `(tactic| simp only [beq_iff_eq, bne_iff_ne, ne_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true, beq_eq_false_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not, not_true_eq_false, not_false_eq_true] at $(⟨h⟩):term)) catch _ => pure [g]
    let [g'] := gs | return none
    g := g'
  return some g

/-- Split what stands in `h` until no choice is left. A list `a ++ [x] ++ b` becomes `a ++ x :: b`. -/
def splitAll (g : MVarId) (h : Name) : MetaM (List MVarId) := do
  let id := mkIdent h
  let gs ← runScript g (← `(tactic| ((try simp only [Option.bind_eq_bind, Option.pure_def, Option.map_eq_map, Option.map_eq_some_iff, Option.bind_eq_some_iff, List.append_assoc, List.cons_append, List.nil_append] at $id:ident); (repeat' split at $id:ident))))
  gs.filterMapM fun g => do
    let gs ← try runScript g (← `(tactic| simp only [Option.bind_eq_bind, Option.pure_def, Option.map_eq_map, Option.map_eq_some_iff, Option.bind_eq_some_iff, List.append_assoc, List.cons_append, List.nil_append, reduceCtorEq] at $id:ident)) catch _ => pure [g]
    let [g] := gs | return none
    tidy g

/-- Unfold `F` once in the fact `h`: one goal for each case that is possible. -/
def openRec (g : MVarId) (r : RecFact) : MetaM (List MVarId) := do
  let old := (← g.getDecl).lctx
  let g ← g.withContext do
    let ty ← instantiateMVars (← r.h.getType)
    -- a literal fuel would be unfolded to the end: only that it is a successor counts
    let lit? := (← fuelPos? r.fn).bind fun i => (r.args[i]?.bind natLit?).map (i, ·)
    let (g, h) ← match lit? with
      | some (i, n + 1) => do
        let p ← withLocalDeclD `m (mkConst ``Nat) fun m => do
          let F := mkAppN (mkConst r.fn) (r.args.set! i (nAdd m 1))
          mkForallFVars #[m] (← mkArrow (mkApp3 ty.getAppFn ty.appFn!.appFn!.appArg! F ty.appArg!) (← g.getType))
        let m ← mkFreshExprSyntheticOpaqueMVar p
        g.assign (mkApp2 m (mkNatLit n) (mkExpectedPropHint (mkFVar r.h) (((← instantiateForall p #[mkNatLit n]).bindingDomain!))))
        let (_, g) ← m.mvarId!.introN 2 [`m, `hrec]
        pure (g, none)
      | _ => do pure (g, some ty)
    let g ← match h with
      | some ty => pure (← (← g.assert `hrec ty (mkFVar r.h)).intro1P).2
      | none => pure g
    try g.clear r.h catch _ => pure g
  let flat := (← flatDefs.get).map fun n => mkIdent n
  let gs ← runScript g (← `(tactic| simp only [$(mkIdent r.fn):ident, $[$flat:ident],*, BitVec.ofNat_eq_ofNat, ↓reduceIte, Nat.reduceBEq, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at $(mkIdent `hrec):ident))
  let mut out := []
  for g in gs do
    for g in ← splitAll g `hrec do
      let some g ← plainFacts g old | continue
      out := out ++ [← openSlices g]
  return out

/-- After the precondition was opened with recursive definitions as they stand: facts `F .. = some l`, one for each use of `F`. -/
partial def factsOfRec (g : MVarId) : MetaM (List MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    unless ← hasRec ty do continue
    -- for all numbers below a literal: one fact each
    if let .forallE _ α (.forallE _ b c _) _ := ty then
      if α.isConstOf ``Nat && !c.hasLooseBVar 0 then
        if let (``LT.lt, #[_, _, .bvar 0, n]) := b.getAppFnArgs then
          if let some n := natLit? n then
            if n ≤ 32 then
              let mut g := g
              for j in [0:n] do
                let h := mkApp2 d.toExpr (mkNatLit j) (← mkDecideProof (ltE (mkNatLit j) (mkNatLit n)))
                let (f, g') ← (← g.assert `hall (← instantiateMVars (← inferType h)).headBeta h).intro1P
                let hS ← g'.withContext <| Term.exprToSyntax (mkFVar f) |>.run'
                let gs ← try runScript g' (← `(tactic| simp only [List.getD_cons_zero, List.getD_cons_succ] at $(⟨hS⟩):term)) catch _ => pure [g']
                let [g'] := gs | return []
                g := g'
              return ← factsOfRec (← g.clear d.fvarId)
    if let some (_, a, _) := ty.eq? then
      -- `(F ..).isSome`, or a match on `F ..`
      let some_ := a.isAppOfArity ``Option.isSome 2
      if some_ || (← isMatcherApp a) then
        let (_, g) ← (← g.assert `hrec ty d.toExpr).intro1P
        let g ← g.clear d.fvarId
        let gs ← if some_ then runScript g (← `(tactic| rw [Option.isSome_iff_exists] at $(mkIdent `hrec):ident)) else pure [g]
        let gs ← gs.flatMapM fun g => splitAll g `hrec
        return ← gs.flatMapM factsOfRec
  return [g]

/-! ### Neighbour checks -/

/-- For a fact `f (a ++ x :: b) = true` or `f (x :: b) = true` where `f` checks neighbours against a relation: the facts about the parts. -/
def splitChain (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := g.withContext do
  let some (_, e, t) := (← instantiateMVars (← h.getType)).eq? | return none
  unless t.isConstOf ``true && e.isApp && e.getAppFn.isConst do return none
  let f := e.appFn!; let L := e.appArg!
  let some fn := f.getAppFn.constName? | return none
  let front := L.isAppOfArity ``List.cons 3
  unless front || L.isAppOfArity ``HAppend.hAppend 6 && L.appArg!.isAppOfArity ``List.cons 3 do return none
  let α := (← whnfR (← inferType L)).appArg!
  let LT ← inferType L
  let id := mkIdent fn
  observing? do
    let R ← withLocalDeclD `a α fun a => withLocalDeclD `b α fun b => withLocalDeclD `l LT fun l => do
      let rest ← mkAppM ``List.cons #[b, l]
      let lhs := mkApp f (← mkAppM ``List.cons #[a, rest])
      let mut ts ← ({} : SimpTheorems).addDeclToUnfold fn
      for n in ← flatDefs.get do ts ← ts.addDeclToUnfold n
      let (r, _) ← simp lhs (← Simp.mkContext (config := {}) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems))
      let (``Bool.and, #[p, q]) := r.expr.getAppFnArgs | throwError "no check of neighbours"
      let tail := mkApp f rest
      let c ← if q == tail then pure p else if p == tail then pure q else throwError "no check of neighbours"
      if c.containsFVar l.fvarId! then throwError "no check of neighbours"
      mkLambdaFVars #[a, b] (← mkEq c (mkConst ``true))
    let all (n : Array Name) (k : Array Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclsD (n.map fun n => (n, fun _ => pure α)) fun xs => do mkForallFVars xs (← k xs)
    let tr ← all #[`a, `b, `c] fun xs => do
      mkArrow (mkApp2 R xs[0]! xs[1]!).headBeta (← mkArrow (mkApp2 R xs[1]! xs[2]!).headBeta (mkApp2 R xs[0]! xs[2]!).headBeta)
    let nil := mkApp f (mkApp (mkConst ``List.nil [0]) α)
    let one ← all #[`a] fun xs => do mkEq (mkApp f (← mkListLit α [xs[0]!])) (mkConst ``true)
    let two ← withLocalDeclD `a α fun a => withLocalDeclD `b α fun b => withLocalDeclD `l LT fun l => do
      let rest ← mkAppM ``List.cons #[b, l]
      mkForallFVars #[a, b, l] (mkApp2 (mkConst ``Iff) (← mkEq (mkApp f (← mkAppM ``List.cons #[a, rest])) (mkConst ``true))
        (mkAnd (mkApp2 R a b).headBeta (← mkEq (mkApp f rest) (mkConst ``true))))
    let prove (p : Expr) (t : TSyntax `tactic) : MetaM Expr := do
      let m ← mkFreshExprSyntheticOpaqueMVar p
      let gs ← runScript m.mvarId! t
      unless gs.isEmpty do throwError "check of neighbours"
      instantiateMVars m
    let flat := (← flatDefs.get).map fun n => mkIdent n
    let hs := #[← prove tr (← `(tactic| (intro a b c h1 h2; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, Nat.ble_eq, Nat.blt_eq, Bool.not_eq_true', decide_eq_false_iff_not] at *; omega))),
      ← prove (← mkEq nil (mkConst ``true)) (← `(tactic| simp only [$id:ident])),
      ← prove one (← `(tactic| (intro a; simp only [$id:ident]))),
      ← prove two (← `(tactic| (intro a b l; simp only [$id:ident, $[$flat:ident],*, Bool.and_eq_true]; try exact and_comm))), mkFVar h]
    let pf ← mkAppOptM (if front then ``chain_split' else ``chain_split) (#[some α, some f, some R] ++ hs.map some |>.insertIdx! 7 none |>.insertIdx! 7 none |> fun a => if front then a else a.insertIdx! 7 none)
    let ty ← instantiateMVars (← inferType pf)
    let (_, g) ← (← g.assert `hparts ty pf).intro1P
    let some g ← tidy g | throwError "check of neighbours"
    return g

/-! ### Questions about the list -/

/-- The smallest terms that ask something of the list `l`. -/
partial def questions (e l : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e with
  | .app .. =>
    if e.getAppArgs.contains l then (if e.hasLooseBVars || acc.contains e || e.getAppFn.isLambda then acc else acc.push e)
    else e.getAppArgs.foldl (fun a x => questions x l a) (questions e.getAppFn l acc)
  | .lam _ t b _ | .forallE _ t b _ => questions b l (questions t l acc)
  | .mdata _ b | .proj _ _ b => questions b l acc
  | _ => acc

/-- The predicate and the list of a question that the lemmas know. -/
def asks? (e : Expr) : Option (Name × Expr × Expr) :=
  match e.getAppFnArgs with
  | (``List.find?, #[_, p, l]) => some (``find_none, p, l)
  | (``List.any, #[_, l, p]) => some (``any_none, p, l)
  | (``List.filter, #[_, p, l]) => some (``filter_none, p, l)
  | (``List.countP, #[_, p, l]) => some (``count_none, p, l)
  | _ => none

/-- `p`, a Boolean term, as a proposition. -/
def asProp (p : Expr) : MetaM Simp.Result := do
  let mut ts : SimpTheorems := {}
  for n in #[``beq_iff_eq, ``bne_iff_ne, ``ne_eq, ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``beq_eq_false_iff_ne, ``Nat.ble_eq, ``Nat.blt_eq] do
    ts ← ts.addConst n
  for n in ← flatDefs.get do ts ← ts.addDeclToUnfold n
  let (r, _) ← simp (← mkEq p.headBeta (mkConst ``true)) (← Simp.mkContext (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems))
  return r

/-- The elements that a list is made of: `x` in front of parts, and the parts that are variables. -/
partial def listParts (L : Expr) : Array Expr × Array Expr :=
  match L.getAppFnArgs with
  | (``List.cons, #[_, x, r]) => let (a, b) := listParts r; (#[x] ++ a, b)
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => let (x, s) := listParts a; let (y, t) := listParts b; (x ++ y, s ++ t)
  | _ => if L.isFVar then (#[], #[L]) else (#[], #[])

/-- Equations that answer the question `q` about a list made of parts, for the parts that the facts settle, and `simp` with them. -/
def answer (q : Expr) : Y Simp.Result := do
  let some (none_, p, L) := asks? q | return { expr := q }
  let (xs, parts) := listParts L
  let mut ts : SimpTheorems := {}
  for n in #[``List.find?_append, ``List.find?_cons, ``List.find?_nil, ``List.any_append, ``List.any_cons, ``List.any_nil, ``List.filter_append, ``List.filter_cons, ``List.filter_nil,
      ``List.countP_append, ``List.countP_cons, ``List.countP_nil, ``Option.none_or, ``Option.or_none, ``Option.some_or, ``Bool.false_or, ``Bool.or_false, ``Bool.true_or, ``Bool.or_true,
      ``List.nil_append, ``List.append_nil, ``Nat.zero_add, ``Nat.add_zero, ``Bool.false_eq_true] do ts ← ts.addConst n
  let bare ← Simp.mkContext (simpTheorems := #[{}]) (congrTheorems := {})
  let mut k := 0
  for x in xs do
    let px := (mkApp p x).headBeta
    let (px', _) ← simp px bare
    let r ← asProp px
    let h? ← do
      if let some h ← omegaProve r.expr then pure (some (← mkEqMPR (← r.getProof) h))
      else if let some h ← omegaProve (mkNot r.expr) then
        let h ← mkAppM ``mt #[← mkAppM ``Eq.mp #[← r.getProof], h]
        pure (some (← mkAppM ``Bool.of_not_eq_true #[h]))
      else pure none
    if h?.isNone then a64Log fun _ => return s!"answer: open {← ppExpr r.expr}"
    let some h := h? | continue
    let some (_, _, v) := (← inferType h).eq? | continue
    let h := mkExpectedPropHint h (← mkEq px'.expr v)
    ts ← ts.add (.other (.mkSimple s!"answer{k}")) #[] h; k := k + 1
  for s in parts do
    -- what is known about every element
    let mut facts := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .forallE _ _ (.forallE _ m _ _) _ := (← instantiateMVars d.type) | continue
      if m.isAppOf ``Membership.mem && m.getAppArgs[3]? == some s then facts := facts.push d.toExpr
    if facts.isEmpty then continue
    let α := (← whnfR (← inferType s)).appArg!
    let h? ← withLocalDeclD `y α fun y => do
      let mem ← mkAppM ``Membership.mem #[s, y]
      withLocalDeclD `hy mem fun hy => do
        let r ← asProp (mkApp p y)
        withLocalDeclD `hq r.expr fun hq => do
          let hs ← facts.mapM fun f => do
            let h := mkApp2 f y hy
            let t ← instantiateMVars (← inferType h)
            let (t', _) ← simp t bare
            let some (_, c, v) := t'.expr.eq? | return (h, t)
            unless v.isConstOf ``true do return (h, t)
            let r ← asProp c
            return (← mkEqMP (← r.getProof) (← mkExpectedTypeHint h t'.expr), r.expr)
          withLocalDeclsDND (hs.map fun (_, t) => (`hs, t)) fun ys => do
            let some h ← omegaProve (mkConst ``False) | return none
            let h := mkAppN (← mkLambdaFVars ys h) (hs.map (·.1))
            -- `¬ p y = true`
            let no ← withLocalDeclD `hp (← mkEq (mkApp p y) (mkConst ``true)) fun hp => do
              mkLambdaFVars #[hp] ((← mkLambdaFVars #[hq] h).beta #[← mkEqMP (← r.getProof) (mkExpectedPropHint hp (← mkEq (mkApp p y).headBeta (mkConst ``true)))])
            return some (← mkLambdaFVars #[y, hy] no)
    if h?.isNone then a64Log fun _ => return s!"answer: part open {← ppExpr s}, {facts.size} facts"
    let some h := h? | continue
    ts ← ts.add (.other (.mkSimple s!"answer{k}")) #[] (← mkAppM none_ #[h]); k := k + 1
  let c ← Simp.mkContext (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp q c #[← Simp.getSimprocs]).1

/-- `T l = T l0` and the like: from the equations of the claim, with the parts that the facts settle taken away. -/
def answered : Y (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, a, b) := (← instantiateMVars d.type).eq? | continue
    unless (asks? a).isSome && (asks? b).isSome do continue
    let r ← answer a
    out := out.push (r.expr, b, ← mkEqTrans (← mkEqSymm (← r.getProof)) d.toExpr)
  return out

/-! ### The claim -/

/-- What an arrival at the head showed not to belong to the claim. -/
abbrev Misfit := Array Nat × Array Nat

/-- The word whose number is an argument. -/
def linkOf? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``BitVec.toNat 2 && (wordLit? e.appArg!).isNone then some e.appArg! else none

/-- `e` with every term that is `k` up to reducible definitions (the type of a byte has two names) written as `k`. -/
def spelled (k e : Expr) : MetaM Expr := do
  if !k.isApp then return e
  let mut out := #[]
  for t in openElems e do
    if t != k && t.getAppFn.constName? == k.getAppFn.constName? && !out.contains t then
      if ← withReducibleAndInstances (isDefEq t k) then out := out.push t
  if out.isEmpty then return e
  return e.replace fun t => if out.contains t then some k else none

/-- The new goals for the loop at `h`, by induction on the fuel of a fact that the registers depend on. -/
def startWalk (g : MVarId) (w : WPv) (h : Nat) (qs : RecFact → X (Array Expr)) (bad : Misfit) : X (Option (Array MVarId)) := g.withContext do
  unless w.r.isAppOfArity ``regs 33 do return none
  let rs := w.r.getAppArgs
  for r in ← recFacts do
    let some fuel ← fuelPos? r.fn | continue
    unless (r.args[fuel]?.bind natLit?).isSome do continue
    let mv ← moving r.fn
    -- the registers, with a record number as the fact has it
    let mut rs := rs
    for i in mv do
      if let some k := (r.args[i]?).bind linkOf? then rs ← rs.mapM fun x => spelled k x
    let some at_ := r.args.zipIdx.findIdx? (fun (a, i) => mv.contains i && match linkOf? a with | some k => rs.any fun x => (x.find? (· == k)).isSome | none => false) | continue
    unless r.list.isFVar do continue
    let k0 := (r.args[at_]!).appArg!
    let l0 := r.list
    let k0W := (r.args[at_]!).appFn!.appArg!
    let T ← qs r
    if T.isEmpty then continue
    a64Log fun _ => return s!"walk {h}: {T.size} questions"
    -- facts about the list, and about the record number
    let mut found := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.fvarId == r.h then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if t.isAppOf ``Env.Ok || t.isAppOf ``Below || t.isAppOf ``Again then continue
      if t.containsFVar l0.fvarId! || ((← spelled k0 t).find? (· == k0)).isSome then found := found.push d
    let Ps := found.zipIdx.filter fun (_, i) => !bad.2.contains i
    let last := (← lastBranch? h).map (·.1) |>.getD h
    let _ := last
    let abs (e k l : Expr) : Expr := e.replace fun t => if t == k0 then some k else if t == l0 then some l else none
    let kT ← inferType k0; let lT ← inferType l0
    let S ← withLocalDeclD `n (mkConst ``Nat) fun n => withLocalDeclD `k kT fun k => withLocalDeclD `l lT fun l =>
      withLocalDeclD `fl (mkConst ``Flags) fun fl => withLocalDeclsD (bad.1.map fun i => (Name.mkSimple s!"t{i}", fun _ => pure wordTy)) fun ts => do
        let mut regs := rs
        for i in [0:rs.size] do regs := regs.set! i (abs rs[i]! k l)
        for (i, t) in bad.1.zip ts do regs := regs.set! i t
        let mut b := { w with r := mkAppN w.r.getAppFn regs, f := fl }.expr
        b ← mkForallFVars (#[fl] ++ ts) b
        for q in T.reverse do b := .forallE `hsame (← mkEq (abs q k l) q) b .default
        for (d, i) in Ps.reverse do b := .forallE (Name.mkSimple s!"p{i}") (abs (← spelled k0 (← instantiateMVars d.type)) k l) b .default
        let F := mkAppN (mkConst r.fn) ((r.args.set! fuel n).set! at_ (mkApp2 (mkConst ``BitVec.toNat) k0W k))
        b := .forallE `hrec (← mkEq F (← mkAppM ``Option.some #[l])) b .default
        mkLambdaFVars #[n] (← mkForallFVars #[k, l] b)
    let n := natLit? r.args[fuel]! |>.getD 0
    let m0 ← mkFreshExprSyntheticOpaqueMVar (mkApp S (mkNatLit 0)).headBeta
    let ms ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD `n (mkConst ``Nat) fun n => do
      mkForallFVars #[n] (.forallE `below (mkApp2 (mkConst ``Below) (mkNatLit h) (mkApp S n).headBeta) (mkApp S (nAdd n 1)).headBeta .default))
    let pf := mkAppN (mkConst ``fuel_ind) #[S, mkNatLit h, m0, ms, mkNatLit n]
    let pf := mkAppN pf (#[k0, l0, mkFVar r.h] ++ Ps.map (·.1.toExpr) ++ (← T.mapM (mkEqRefl ·)) ++ #[w.f] ++ bad.1.map (rs[·]!))
    g.assign (mkExpectedPropHint pf (← instantiateMVars (← g.getType)))
    let names := [`k, `l, `hrec] ++ (Ps.map fun (_, i) => Name.mkSimple s!"p{i}").toList ++ (T.map fun _ => `hsame).toList ++ [`fl] ++ (bad.1.map fun i => Name.mkSimple s!"t{i}").toList
    let (_, z) ← m0.mvarId!.introN names.length names
    let (_, s) ← ms.mvarId!.introN (names.length + 2) ([`n, `below] ++ names)
    let mut out := #[]
    for g in [z, s] do
      -- the fact of the claim is the last one about `F`
      let some r ← g.withContext do return (← recFacts).back? | throwError "walk"
      for g in ← openRec g r do
        let mut g := g
        -- the only record there is
        if let some k := (← g.getDecl).lctx.findFromUserName? `k |>.map (·.toExpr) then
          if let (some h, _) ← g.withContext ((omegaProve (natEq (mkApp2 (mkConst ``BitVec.toNat) k0W k) (mkNatLit 0))).run #[]) then
            let (e, h) ← g.withContext do
              let e ← mkEq k (mkApp2 (mkConst ``BitVec.ofNat) k0W (mkNatLit 0))
              let h ← mkExpectedTypeHint h (← mkEq (mkApp2 (mkConst ``BitVec.toNat) k0W k) (← mkAppM ``BitVec.toNat #[e.appArg!]))
              return (e, ← mkExpectedTypeHint (← mkAppM ``BitVec.eq_of_toNat_eq #[h]) e)
            let (f, g') ← (← g.assert `hk e h).intro1P
            g ← subst g' f
        for d in ← g.withContext getLCtx do
          if let some g' ← (try splitChain g d.fvarId catch _ => return none) then g := g'
        out := out.push g
    return some out
  return none

/-- Equal words, where one of them may still have a choice that the facts of the path settle. -/
partial def chosenEq (a b : Expr) : Y Expr := do
  if a == b then return ← mkEqRefl a
  if b.isAppOfArity ``ite 5 && !(a.isAppOfArity ``ite 5 && a.getArg! 1 == b.getArg! 1) then
    let #[α, p, i, x, y] := b.getAppArgs | throwError "choice"
    match ← decideP p with
    | .yes h => return ← mkEqTrans (← chosenEq a x) (← mkEqSymm (mkAppN (mkConst ``ite_eq_left_of_eq_true [1]) #[α, p, i, x, y, h]))
    | .no h => return ← mkEqTrans (← chosenEq a y) (← mkEqSymm (mkAppN (mkConst ``ite_eq_right_of_eq_false [1]) #[α, p, i, x, y, h]))
    | .open_ => throwError "a choice that is open"
  wordEq a b
/-- Contents with the same stores. -/
partial def contentsEq (c c' : Expr) : Y Expr := do
  if c == c' then return ← mkEqRefl c
  -- numerals may be written in two ways
  if c.isAppOf ``Mm.base then if ← withReducibleAndInstances (isDefEq c c') then return ← mkExpectedTypeHint (← mkEqRefl c) (← mkEq c c')
  let (``Mm.wr, #[o, s, v, m]) := c.getAppFnArgs | throwError "the contents change"
  let (``Mm.wr, #[o', s', v', m']) := c'.getAppFnArgs | throwError "the contents change"
  unless o == o' && s == s' do throwError "the contents change"
  mkCongr (← mkCongrArg (mkApp2 (mkConst ``Mm.wr) o s) (← chosenEq v v')) (← contentsEq m m')

/-- The goal is at the head again: the claim for a record that this one links to. -/
def closeWalk (g : MVarId) (w : WPv) (ih : LocalDecl) (misfit : IO.Ref Misfit) : X Unit := g.withContext do
  let ty := (← instantiateMVars ih.type).appArg!
  let rs := w.r.getAppArgs
  let act : Y Unit := do
    let known ← answered
    let mut why := m!"no record fits"
    for r in ← recFacts do
      unless r.list.isFVar do continue
      let r? : Except MessageData Expr ← tryCatchRuntimeEx (do
        let mut e := ty
        let mut pf := ih.toExpr
        let mut bad : Misfit := (#[], #[])
        -- `k`, `l` and the fact itself
        let .forallE _ _ (.forallE _ _ (.forallE _ F _ _) _) _ := e | throwError "walk"
        let some (_, F, _) := F.eq? | throwError "walk"
        unless F.getAppFn.constName? == some r.fn do throwError "another definition"
        let mut k? : Option Expr := none
        for (a, b) in F.getAppArgs.zip r.args do
          if a.hasLooseBVars then k? := linkOf? b
          else unless a == b do throwError "another argument"
        let some k := k? | throwError "no record number"
        e ← instantiateForall e #[k, r.list, mkFVar r.h]; pf := mkApp3 pf k r.list (mkFVar r.h)
        repeat
          let .forallE n d b _ := e | break
          let x ← match n with
            | `fl => pure w.f
            | `hsame => do
              let some h ← same known d | throwError "another answer: {d}"
              pure h
            | .str .anonymous s =>
              let some i := (s.drop 1).toNat? | throwError "walk"
              if s.startsWith "t" then pure rs[i]! else
                match ← fact d with
                | some h => pure h
                | none => bad := (bad.1, bad.2.push i); mkFreshExprSyntheticOpaqueMVar d
            | _ => throwError "walk"
          pf := mkApp pf x; e := b.instantiate1 x
        let some w' := wp? e | throwError "walk"
        let rs ← rs.mapM fun x => spelled k x
        unless w'.E == w.E do throwError "the exclusive monitor changes"
        let mut same := #[]
        for (c, c') in (listElems w.C).zip (listElems w'.C) do
          same := same.push (← if c == c' then pure (sameRefl c) else do
            let h ← contentsEq c c'
            withLocalDeclD `j (mkConst ``Nat) fun j => do
              mkLambdaFVars #[j] (← mkCongrFun (← mkCongrArg (mkConst ``Mm.get) h) j))
        let mut hits := 0
        for (a, b, i) in rs.zip (w'.r.getAppArgs.zipIdx) do
          let own := (b.find? (· == k)).isSome
          if own && a == b then hits := hits + 1
          if a == b then continue
          let ok ← try discard <| chosenEq a b; pure true catch _ => pure false
          if ok && own then hits := hits + 1
          unless ok do bad := (bad.1.push i, bad.2)
        -- a register that depends on the record number decides whether it is this record; others may hold what an earlier loop has left
        if hits == 0 then throwError "another record"
        unless bad.1.isEmpty && bad.2.isEmpty do
          misfit.set bad; throwError "misfit"
        convE w w'.r w'.C (mkAppN (mkConst ``regs_congr) (rs ++ w'.r.getAppArgs ++ (← (rs.zip w'.r.getAppArgs).mapM fun (a, b) => chosenEq a b))) (← sameList (listElems w.C).toList (listElems w'.C).toList same.toList) pf
        >>= fun e => return Except.ok e) fun ex => return .error ex.toMessageData
      match r? with
      | .ok pf => g.assign pf; return
      | .error m => why := m!"{why}\n{m}"
    a64Log fun _ => return s!"walk: {← why.toString} {← ppGoal g}"
    throwError "walk: no record fits"
  discard <| act.run #[]
where
  fact (d : Expr) : Y (Option Expr) := do
    for x in ← getLCtx do
      if !x.isImplementationDetail && (← instantiateMVars x.type) == d then return some x.toExpr
    try omegaProve d catch _ => return none
  same (known : Array (Expr × Expr × Expr)) (d : Expr) : Y (Option Expr) := do
    let some (_, a, b) := d.eq? | return none
    for (a', b', h) in known do
      if a' == a && b' == b then return some h
      if ← withReducibleAndInstances (isDefEq a' a <&&> isDefEq b' b) then return some h
      a64Log fun _ => return s!"answer: have {← ppExpr a'}"
    return none

end Arm64.Prove
