import Arm64.Prove.LoopTac
import Arm64.Prove.Records
/-!
Summary of a counted loop that fills one record per iteration (lemmas in `Records.lean`).

As `planLoop`, with several stores to a segment: each at a fixed place in a record, and the records next to each other. The counter may grow by
more than one, against a limit that is a multiple of the same number. Used where the precondition was opened with recursive definitions.
-/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

structure RecPlan where
  off : Nat
  stride : Nat := 0
  /-- place in the record, size; the newest store first -/
  flds : Array (Nat × Expr)
  /-- the values as functions of the index -/
  vals : Array Expr := #[]

def RecPlan.list (p : RecPlan) : MetaM Expr :=
  return ← mkListLit (mkConst ``Fld) ((p.flds.zip p.vals).toList.map fun ((d, sz), v) => mkApp3 (mkConst ``Fld.mk) (mkNatLit d) sz v)

def RecPlan.contents (p : RecPlan) (n c0 : Expr) : MetaM Expr := do
  return mkApp (mkConst ``Mm.base) (mkAppN (mkConst ``recs) #[mkNatLit p.off, mkNatLit p.stride, n, ← p.list, mkApp (mkConst ``Mm.get) c0])

/-- A bound on `i` from the condition that `c * i` is not `c * T`. -/
def strideBound (P i : Expr) : MetaM (Option (Array Expr)) := do
  let some q := P.not? | return none
  let some (_, a, b) := q.eq? | return none
  let some w ← widthOf? a | return none
  unless w == 64 do return none
  -- a shift by a literal is a product
  let times (e : Expr) : Expr := e.replace fun t =>
    if t.isAppOfArity ``HShiftLeft.hShiftLeft 6 then (natLit? t.appArg!).bind fun k => if k < 32 then some (bMul w (litW w (2 ^ k)) t.appFn!.appArg!) else none
    else none
  let (l, s) := (parseLin (bSub w (times a) (times b))).run {}
  let p := polyOf l s.atoms.size w
  let some k := s.atoms.findIdx? (· == i) | return none
  unless s.atoms.zipIdx.all fun (a, j) => j == k || !a.containsFVar i.fvarId! do return none
  let c := p[k + 1]!
  -- the multiple of the index on one side, the limit on the other
  let neg := c ≥ 2 ^ (w - 1)
  let m := if neg then 2 ^ w - c else c
  unless m > 1 && m < 2 ^ 32 do return none
  let rest := (p.set! (k + 1) 0).map fun x => if neg then x else (2 ^ w - x) % 2 ^ w
  let small := rest.map fun x => if x < 2 ^ (w - 1) then (x % m == 0, x / m) else ((2 ^ w - x) % m == 0, 2 ^ w - (2 ^ w - x) / m)
  unless small.all (·.1) do return none
  return some #[leE (wordNat i) (wordNat (buildLin s.atoms (small.map (·.2)) w))]

/-- Work in the context of iteration `i`; `known`: with the values that the loop has stored. -/
def insideRecs {α} [Inhabited α] (p : Plan) (rs : Array (Option RecPlan)) (w : WPv) (known : Bool) (k : Expr → Expr → Array Expr → WPv → X α) : X α :=
  p.inside w false fun i fl ts w1 => do
    let byteFn ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    withLocalDeclsD (rs.mapIdx fun k _ => (Name.mkSimple s!"stored{k}", fun _ => pure byteFn)) fun gs => do
      let cs ← (listElems w1.C).mapIdxM fun j c => do
        match rs[j]! with
        | none => return c
        | some r => if known then r.contents (wordNat i) c else return mkApp (mkConst ``Mm.base) gs[j]!
      k i fl ts { w1 with C := ← mkListLit (mkConst ``Mm) cs.toList }

def planRecs (w : WPv) (h last len : Nat) : X (Option (Plan × Array (Option RecPlan))) := do
  let lctx ← getLCtx
  let outer (e : Expr) (ok : Array Expr := #[]) : Bool := !e.hasMVar && !e.hasAnyFVar fun f => !lctx.contains f && !ok.contains (.fvar f)
  let goal (w : WPv) : X MVarId := return (← mkFreshExprSyntheticOpaqueMVar w.expr).mvarId!
  let saved ← Meta.saveState; let st ← get
  let probing (b : Bool) : X Unit := modify fun s => { s with probing := b, asked := {} }
  let cs := listElems w.C
  let none_ : Array (Option Store) := cs.map fun _ => none
  let act : X (Option (Plan × Array (Option RecPlan))) := do
    probing true
    let plan ← IO.mkRef (none : Option (Plan × Array (Option RecPlan)))
    let out ← probe h last len (← goal w) fun w' _ => do
      unless w'.E == w.E do throwError "the exclusive monitor changes"
      let mut steps := (w.r.getAppArgs.zip w'.r.getAppArgs).map fun (a, b) => growth? a b
      let mut rs := #[]
      for (c, c') in cs.zip (listElems w'.C) do
        let some new := newStores c c' | throwError "stores"
        if new.isEmpty then rs := rs.push none; continue
        let some os := new.mapM fun (o, _, _) => natLit? o | throwError "place of a store"
        let off := os.foldl min os[0]!
        rs := rs.push (some { off, flds := (os.zip new).map fun (o, _, s, _) => (o - off, s) : RecPlan })
      if let some (p, old) ← plan.get then
        steps := (steps.zip p.steps).map fun (a, b) => meet (some { width := 64, by_ := 0 }) a b
        unless (rs.zip old).all (fun (a, b) => a.map (·.off) == b.map (·.off) && a.map (·.flds) == b.map (·.flds)) do throwError "stores differ"
      plan.set (some ({ steps, stores := none_, vals := none_.map fun _ => none, invs := #[] }, rs))
    let some (p0, rs0) ← plan.get | return none
    unless rs0.any (·.isSome) && out > 0 do return none
    let mut p := p0
    let compare (p : Plan) (rs : Array (Option RecPlan)) (i : Expr) (w1 w' : WPv) (sure : Bool) : X (Array (Option Step) × Array (Option RecPlan) × Array (Array Expr)) := do
      unless w'.E == w1.E do throwError "the exclusive monitor changes"
      let mut steps := p.steps
      for ((a, b), k) in (w1.r.getAppArgs.zip (w'.r.getAppArgs)).zipIdx do
        if let some d := p.steps[k]! then
          if a != b || d.by_ != 0 then
            unless growth? a b (some d) == some d do
              let v := partWidth b
              let again := if v < d.width && (part? v w.r.getAppArgs[k]!).isSome then some { width := v, by_ := d.by_ % 2 ^ v } else none
              steps := steps.set! k again
      let mut rs' := #[]; let mut vals := #[]
      for (r?, c1, c') in rs.zip ((listElems w1.C).zip (listElems w'.C)) do
        let some new := newStores c1 c' | throwError "stores"
        match r? with
        | none => unless new.isEmpty do throwError "stores differ"
                  rs' := rs'.push none; vals := vals.push #[]
        | some r =>
          unless new.size == r.flds.size do throwError "stores differ"
          let mut stride := r.stride
          for ((o, sz, _), (d, sz')) in new.zip r.flds do
            unless sz == sz' do throwError "stores of two sizes"
            if stride == 0 then
              let some a := offWord? o | throwError "place of a store"
              let (l, s) := (parseLin (wSub a (wordLit (r.off + d)))).run {}
              let q := polyOf l s.atoms.size
              let some k := s.atoms.findIdx? (· == i) | throwError "place of a store"
              stride := q[k + 1]!
            unless (← pure (((offWord? o).bind fun a => linConst? (wSub a (wAdd (wordLit (r.off + d)) (wMul (wordLit stride) i)))) == some 0)) do
              if sure then
                if let (none, _) ← (omegaProve (natEq o (natAdd (mkNatLit (r.off + d)) (natMul stride (wordNat i))))).run #[] then throwError "records are not next to each other"
              else throwError "records are not next to each other"
          unless stride > 0 && stride < 2 ^ 32 && r.flds.all (fun (d, sz) => d + (byteAt.szOf sz).getD 1000 ≤ stride) do throwError "size of a record"
          rs' := rs'.push (some { r with stride }); vals := vals.push (new.map (·.2.2))
      return (steps, rs', vals)
    let cands ← IO.mkRef (#[] : Array Expr)
    let rsR ← IO.mkRef rs0
    for round in [0:6] do
      cands.set #[]
      let steps ← IO.mkRef p.steps
      let p1 := p
      let rs ← rsR.get
      let out ← insideRecs p1 rs w false fun i _ _ w1 => do
        probe h last len (← goal w1) fun w' cs' => do
          let (new, rs', _) ← compare p1 rs i w1 w' false
          rsR.set rs'
          steps.modify fun s => (p1.steps.zip (s.zip new)).map fun (o, a, b) => meet o a b
          for c in cs' do
            unless c.containsFVar i.fvarId! do
              unless outer c do throwError "a condition on data: {c}"
              continue
            let bs? ← do match ← boundsFrom c i with | some bs => pure (some bs) | none => strideBound c i
            let some bs := bs? | throwError "a condition that gives no bound: {c}"
            for b in bs do
              if outer b #[i] then
                let b ← mkLambdaFVars #[i] b
                unless (← cands.get).contains b do cands.modify (·.push b)
      if out == 0 then return none
      if (← steps.get) == p.steps then break
      if round == 5 then throwError "registers"
      p := { p with steps := ← steps.get }
    if (← cands.get).all (!·.hasFVar) then return none
    probing false
    let rs ← rsR.get
    let mut invs := #[]
    for b in ← cands.get do
      let ((some _), _) ← (omegaProve (mkApp b (wordLit 0)).headBeta).run #[] | continue
      invs := invs.push b
    for _ in [0:invs.size + 1] do
      let p1 := { p with invs }
      let bad ← IO.mkRef (#[] : Array Expr)
      let vals ← IO.mkRef (none : Option (Array (Array Expr)))
      discard <| insideRecs p1 rs w false fun i _ _ w1 => do
        withLocalDeclsDND (invs.map fun b => (`hinv, (mkApp b i).headBeta)) fun _ => do
          probe h last len (← goal w1) fun w' _ => do
            for b in invs do
              if let (none, _) ← (omegaProve (mkApp b (wAdd i (wordLit 1))).headBeta).run #[] then
                unless (← bad.get).contains b do bad.modify (·.push b)
            unless (← bad.get).isEmpty do return
            if let (none, _) ← (omegaProve (noWrap i)).run #[] then throwError "the index may wrap"
            let (steps, _, vs) ← compare p1 rs i w1 w' true
            unless steps == p1.steps do throwError "registers"
            for (d, x) in p1.steps.zip w'.r.getAppArgs do
              if d.isNone then unless outer x #[i] do throwError "a register depends on its value before"
            let vs ← vs.mapM fun v => v.mapM fun x => do
              unless outer x #[i] do throwError "a stored value depends on earlier iterations"
              mkLambdaFVars #[i] x
            if let some old ← vals.get then unless old == vs do throwError "values differ"
            vals.set (some vs)
      let b ← bad.get
      if b.isEmpty then
        let some vs ← vals.get | throwError "no way back"
        return some (p1, (rs.zip vs).map fun (r, v) => r.map fun r => { r with vals := v })
      invs := invs.filter (!b.contains ·)
    throwError "invariants"
  let r ← tryCatchRuntimeEx (do let r ← act; return Except.ok r) fun ex => return .error (← ex.toMessageData.toString)
  saved.restore; set st
  match r with
  | .ok p => return p
  | .error m => a64Log fun _ => return s!"records {h}: no summary: {m}"
                return none

/-- Summarise the loop at the head of which the goal is, if it fills records. -/
def startRecs (g : MVarId) (w : WPv) (h : Nat) : X (Option MVarId) := g.withContext do
  unless w.r.isAppOfArity ``regs 33 do return none
  let some (last, len) ← lastBranch? h | return none
  if (← get).unroll.contains (h, last) then return none
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let some (p, rs) ← planRecs w h last len | return none
  a64Log fun _ => return s!"records {h}: strides {rs.map fun r => r.map (·.stride)} bounds {p.invs.size}"
  let cs := listElems w.C
  let act : Y MVarId := do
    let S ← insideRecs p rs w true fun i fl ts w1 => do
      let mut b := w1.expr
      for v in p.invs.reverse do b ← mkArrow (mkApp v i).headBeta b
      mkLambdaFVars #[i] (← mkForallFVars (#[fl] ++ ts) b)
    let at_ (i : Expr) := (mkApp S i).headBeta
    let stepTy ← withLocalDeclD `i wordTy fun i => do
      let ih := mkApp3 (mkConst ``Again) (mkNatLit h) (mkNatLit last) (← mkArrow (noWrap i) (at_ (wAdd i (wordLit 1))))
      mkForallFVars #[i] (.forallE `again ih (at_ i) .default)
    let m ← mkFreshExprSyntheticOpaqueMVar stepTy
    let z := wordLit 0
    let any := (w.r.getAppArgs.zip p.steps).filterMap fun (x, d) => (Step.any? d).bind fun v => if v == 64 then some x else (parts? (64 - v) x).map (·.1)
    let hs ← p.invs.mapM fun b => do
      let some h ← omegaProve (mkApp b z).headBeta | throwError "invariant at the start"
      return h
    let pf := mkAppN (mkApp2 (mkConst ``count_up) S m) (#[w.f] ++ any ++ hs)
    let mut e ← instantiateForall (at_ z) (#[w.f] ++ any)
    for _ in p.invs do e := e.bindingBody!
    let some w0 := wp? e | throwError "state"
    let mut same := []
    for (c, k) in cs.zipIdx do
      same := (← match rs[k]! with
        | none => pure (sameRefl c)
        | some r => do
          let F ← r.list
          pure (mkAppN (mkConst ``recs_zero) #[mkNatLit r.off, mkNatLit r.stride, wordNat z, F, mkApp (mkConst ``Mm.get) c,
            mkExpectedPropHint (rfl' (mkConst ``Nat) (mkNatLit 0)) (natEq (wordNat z) (mkNatLit 0))])) :: same
    let hC ← sameList cs.toList (listElems w0.C).toList same.reverse
    g.assign (← convE w w0.r w0.C (← regsEq w.r w0.r) hC pf)
    return m.mvarId!
  let (m, _) ← act.run #[]
  let names := [`i, `again, `fl] ++ (p.names.map (·.1)).toList ++ p.invs.toList.map fun _ => `hinv
  let (_, g) ← m.introN names.length names
  loopStat.modify fun s => { s with used := h :: s.used }
  return some g

end Arm64.Prove
