import Arm64.Prove.Drive
import Arm64.Prove.Loop
import Arm64.Prove.Records
/-!
Loop summaries for the executor (lemmas in `Loop.lean`).

At the first instruction of a loop, the plan of a summary is found by trial runs of one iteration, which are thrown away:
1. From the state before the loop: how much each register grows, and where the iteration stores. A register that doesn't grow by a constant
   can hold anything at the head of the loop. A register may also grow in its lower part only (`w` registers): then the growth is one of
   words of that width, and the bits above are 0 or, if the loop starts with an argument in its register, anything.
2. From the state after `i` iterations: the conditions under which the run stays in the loop. Each is linear in `i` and gives a bound
   on `i`, tried as an invariant.
3. The same with the invariants: they hold for `i + 1`, every access is inside its segment, and the values that are stored are functions
   of `i` and of what is known before the loop.
The rule is the last resort: a run goes without it first. It is used when that run fails, or when a path comes back to a loop whose exit was open, the
loop has a plan and nothing bounds the iterations of all such loops of the path together by `unrollLimit`. If a step above fails, the loop is unrolled. A plan is only a guess: `startLoop` and `closeLoop` prove what they claim with `count_up`.
-/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

initialize codeCache : IO.Ref (Std.HashMap Nat (Option Instr)) ← IO.mkRef {}
/-- What the proof did about loops, for its last message. -/
structure LoopStat where
  /-- heads at which a summary was used -/
  used : List Nat := []
  trials : Nat := 0
  /-- how often one path left the same branch open, at most -/
  opens : Nat := 0
  deriving Inhabited
initialize loopStat : IO.Ref LoopStat ← IO.mkRef {}
/-- Loops with at most so many iterations are unrolled, one path for each, as long as that works. For several loops in a row the numbers
multiply. -/
def unrollLimit : Nat := 64
/-- Trial runs so far for a branch, in the run without summaries. A few are enough. -/
initialize asked : IO.Ref (Std.HashMap Nat Nat) ← IO.mkRef {}

def peek (a : Nat) : X (Option Instr) := do
  if let some r := (← codeCache.get)[a]? then return r
  let r := instr (← read).image (BitVec.ofNat 64 a)
  codeCache.modify (·.insert a r)
  return r

/-- The last of the next instructions that jumps back to `h`, and the number of instructions up to it. A body that calls a function, or that
has more than a few branches, has no summary: this is known before any trial run. -/
def lastBranch? (h : Nat) : X (Option (Nat × Nat)) := do
  let mut last : Option (Nat × Nat × Nat) := none; let mut branches := 0
  for k in [0:64] do
    let a := h + 4 * k
    let some i ← peek a | break
    let d? := match i with
      | .b d | .bcond _ d | .cbz _ _ _ d | .tbz _ _ _ d => some d
      | _ => none
    if i matches .bl _ | .blr _ | .br _ | .ret _ then break
    if let some d := d? then
      branches := branches + 1
      if (a + d.toNat) % 2 ^ 64 == h then last := some (a, k + 1, branches)
  let some (e, n, k) := last | return none
  return if k ≤ 4 then some (e, n) else none

/-- Whether the image has a loop that a summary could be about. Read off the code alone: what the threads of a run have seen so far
depends on their timing. -/
def anyLoop : X Bool := do
  for c in (← read).image.code do
    for k in [0:c.size / 4] do
      let a := c.base.toNat + 4 * k
      let d? := match ← peek a with
        | some (.b d) | some (.bcond _ d) | some (.cbz _ _ _ d) | some (.tbz _ _ _ d) => some d
        | _ => none
      let some d := d? | continue
      let h := (a + d.toNat) % 2 ^ 64
      if h ≤ a && c.base.toNat ≤ h then if (← lastBranch? h).isSome then return true
  return false

/-- The loops that the goal is in: the newest hypothesis, first and last instruction. -/
def insideLoop? (g : MVarId) : MetaM (Option (LocalDecl × Nat × Nat)) := do
  let mut out := none
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    if d.type.isAppOfArity ``Again 3 then
      let a := d.type.getAppArgs
      if let (some h, some e) := (natLit? a[0]!, natLit? a[1]!) then out := some (d, h, e)
  return out

structure Store where
  /-- offset in the segment at the start, a number -/
  off : Expr
  bytes : Nat
  sz : Expr

/-- Growth of a register per iteration, as a word of `width` bits. The bits above are 0, or can be anything if `free`. -/
structure Step where
  width : Nat
  by_ : Nat
  free : Bool := false
deriving BEq, Repr, Inhabited

structure Plan where
  /-- growth of each register per iteration; `none`: anything -/
  steps : Array (Option Step)
  /-- for each segment -/
  stores : Array (Option Store)
  /-- the value stored in iteration `i`, as a function -/
  vals : Array (Option Expr)
  /-- what holds at the head after `i` iterations, as functions -/
  invs : Array Expr

def linExpr (e : Expr) (w : Nat := 64) : Expr :=
  let (l, s) := (parseLin e).run {}
  buildLin s.atoms (polyOf l s.atoms.size w) w

/-- `e` as a number, if it is one after linear arithmetic. -/
def linConst? (e : Expr) (w : Nat := 64) : Option Nat := wordLit? (linExpr e w)

/-- `x` made as wide as a register, from `w` bits. -/
def upE (w : Nat) (x : Expr) : Expr := if w == 64 then x else bvSet 64 w x
/-- The part of a register that is a word of `w` bits, if the bits above are 0. -/
def part? (w : Nat) (e : Expr) : Option Expr :=
  if w == 64 then some e else
  if let some n := wordLit? e then if n < 2 ^ w then some (litW w n) else none else
  match e.getAppFnArgs with
  | (``BitVec.setWidth, #[v, _, x]) => if natLit? v == some w then some x else none
  | _ => none
/-- The upper bits and the lower `w` bits of a register, if both are plain to see. -/
def parts? (w : Nat) (e : Expr) : Option (Expr × Expr) := do
  guard (w < 64)
  if let some x := part? w e then return (litW (64 - w) 0, x)
  if e.isFVar then return (mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 64) (mkNatLit w) (mkNatLit (64 - w)) e, bvSet w 64 e)
  let (_, m, y, x) ← appParts? e
  guard (m == w); return (y, x)
/-- Width of what `part?` finds. -/
def partWidth (e : Expr) : Nat :=
  match e.getAppFnArgs with
  | (``BitVec.setWidth, #[v, _, _]) => match natLit? v with | some v => if v < 64 then v else 64 | none => 64
  | _ => 64
/-- The index in a sum of words of `w` bits. -/
def lowIx (w : Nat) (i : Expr) : Expr := if w == 64 then i else
  match wordLit? i with
  | some n => litW w (n % 2 ^ w)
  | none => bvSet w 64 i

/-- Growth from `a` to `b`, in whole registers or in their lower parts; `like`: only a growth of this kind. -/
def growth? (a b : Expr) (like : Option Step := none) : Option Step :=
  if a == b && like.isNone then some { width := 64, by_ := 0 } else
  let at_ (w : Nat) : Option Step := do
    let x ← part? w a; let y ← part? w b
    return { width := w, by_ := ← linConst? (bSub w y x) w }
  let free (w : Nat) : Option Step := do
    let (_, x) ← parts? w a; let (_, y) ← parts? w b
    return { width := w, by_ := ← linConst? (bSub w y x) w, free := true }
  match like with
  | some d => if d.free then free d.width else at_ d.width
  | none =>
    let low (w : Nat) : Option Step := if w < 64 then at_ w <|> free w else none
    at_ 64 <|> low (partWidth b) <|> low (partWidth a)

/-- What two ways through the loop have in common; `old` is the guess that both started from. -/
def meet (old a b : Option Step) : Option Step := if a == b then a else if a == old then b else if b == old then a else none

/-- `Mm.get` with the function of the filled part. -/
def filledE (s : Store) (n : Expr) (g : Expr) (c0 : Expr) : Expr :=
  mkApp (mkConst ``Mm.base) (mkApp4 (mkConst ``fill) s.off (natMul s.bytes n) g (mkApp (mkConst ``Mm.get) c0))
def genE (s : Store) (v : Expr) : Expr := mkApp2 (mkConst ``gen) (mkNatLit s.bytes) v
def noWrap (i : Expr) : Expr := ltE (nAdd (wordNat i) 1) (mkNatLit (2 ^ 64))

/-- Registers and memory after `i` iterations. -/
def Plan.state (p : Plan) (w : WPv) (i : Expr) (ts : Array Expr) (gs : Array Expr) : MetaM WPv := do
  let rs := w.r.getAppArgs
  let mut out := rs; let mut t := 0
  for k in [0:rs.size] do
    match p.steps[k]! with
    | some ⟨_, 0, _⟩ => pure ()
    | some ⟨v, d, free⟩ =>
      let some x := if free then (parts? v rs[k]!).map (·.2) else part? v rs[k]! | throwError "register"
      let y := linExpr (bAdd v x (bMul v (litW v d) (lowIx v i))) v
      if free then out := out.set! k (bvAppend (64 - v) v ts[t]! y); t := t + 1
      else out := out.set! k (upE v y)
    | none => out := out.set! k ts[t]!; t := t + 1
  let cs := (listElems w.C).mapIdx fun k c => match p.stores[k]! with
    | none => c
    | some s => filledE s (wordNat i) gs[k]! c
  return { w with r := mkAppN w.r.getAppFn out, C := ← mkListLit (mkConst ``Mm) cs.toList }

/-- Is something about this register arbitrary at the head? The width of that part. -/
def Step.any? : Option Step → Option Nat
  | none => some 64
  | some ⟨v, d, free⟩ => if free && d != 0 then some (64 - v) else none

/-- Names and widths of what is arbitrary at the head. -/
def Plan.names (p : Plan) : Array (Name × Nat) := Id.run do
  let mut out := #[]
  for k in [0:p.steps.size] do if let some v := Step.any? p.steps[k]! then out := out.push (Name.mkSimple s!"t{k}", v)
  return out

/-- Work in the context of iteration `i`: index, flags, registers that can hold anything, and what the loop has stored, if `vals` doesn't
give it. -/
def Plan.inside {α} [Inhabited α] (p : Plan) (w : WPv) (known : Bool) (k : Expr → Expr → Array Expr → WPv → X α) : X α :=
  withLocalDeclD `i wordTy fun i => withLocalDeclD `fl (mkConst ``Flags) fun fl =>
  withLocalDeclsD (p.names.map fun (n, v) => (n, fun _ => pure (bvTy v))) fun ts => do
    let byteFn ← mkArrow (mkConst ``Nat) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    withLocalDeclsD (p.stores.mapIdx fun k _ => (Name.mkSimple s!"stored{k}", fun _ => pure byteFn)) fun gs => do
      let gs := gs.mapIdx fun k g => match p.stores[k]!, p.vals[k]! with
        | some s, some v => if known then genE s v else g
        | _, _ => g
      k i fl ts { (← p.state w i ts gs) with f := fl }

/-- One iteration in all ways. `back` sees the states that arrive at the head again, with the conditions on the way. Returns the number
of ways out. -/
partial def probe (h last len : Nat) (g : MVarId) (back : WPv → Array Expr → X Unit) : X Nat := do
  -- each instruction on a few paths
  let fuel ← IO.mkRef (4 * len)
  let rec go (g : MVarId) (first : Bool) (conds : Array Expr) : X Nat := do
    let some w := wp? (← instantiateMVars (← g.getType)).consumeMData | throwError "not a state"
    let some a := wordLit? w.pc | return 1
    unless first do
      if a == h then g.withContext (back w conds); return 0
      if a < h || a > last then return 1
    if (← fuel.get) == 0 then throwError "long iteration"
    fuel.modify (· - 1)
    modify fun s => { s with want := none, fresh := #[], loops := false }
    let some new ← stepWP g w | return 1
    let fresh := (← get).fresh
    let mut out := 0
    for g in new do
      let conds ← match fresh.find? (·.1 == g) with
        | some (_, f) => g.withContext do return conds.push (← instantiateMVars (← f.getType))
        | none => pure conds
      out := out + (← go g false conds)
    return out
  go g true #[]

/-- The stores on top of `c0`. -/
partial def newStores (c0 c : Expr) (acc : Array (Expr × Expr × Expr) := #[]) : Option (Array (Expr × Expr × Expr)) :=
  if c == c0 then some acc else
  match c.getAppFnArgs with
  | (``Mm.wr, #[o, s, v, c']) => newStores c0 c' (acc.push (o, s, v))
  | _ => none

/-- `x`, a word of `w` bits, with `i` alone, up to the sign: from `x = 0` follows `i = T` for the lower `w` bits of `i`. -/
def solveFor? (x i : Expr) (w : Nat := 64) : Option Expr := do
  let (l, s) := (parseLin x).run {}
  let p := polyOf l s.atoms.size w
  let k ← s.atoms.findIdx? (· == lowIx w i)
  guard (s.atoms.zipIdx.all fun (a, j) => j == k || !a.containsFVar i.fvarId!)
  let rest := buildLin s.atoms (p.set! (k + 1) 0) w
  if p[k + 1]! == 1 then return linExpr (bNeg w rest) w
  if p[k + 1]! == 2 ^ w - 1 then return rest
  none

/-- Bounds on `i` that the condition to stay in the loop suggests, for iteration `i` at the head. `none`: not a condition on `i` alone. -/
def boundsFrom (P i : Expr) : MetaM (Option (Array Expr)) := do
  let (neg, p) := match P.not? with | some p => (true, p) | none => (false, P)
  let num (w : Nat) (x : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) x
  let width (x : Expr) : MetaM (Option Nat) := return (← widthOf? x).filter fun w => 8 ≤ w && w ≤ 64
  match p.getAppFnArgs with
  | (``Eq, #[_, a, b]) =>
    -- bytes before the first `b` of a list
    if let (true, (``List.getD, #[_, l, j, _])) := (neg, a.getAppFnArgs) then
      let some first ← idxOf? l b | return none
      -- the index itself has the same bound: otherwise a sum with it might have wrapped
      return some #[leE j first, leE (wordNat i) first]
    unless neg do return none
    let some w ← width a | return none
    let some T := solveFor? (bSub w a b) i w | return none
    return some #[leE (wordNat i) (num w T)]
  | (n, #[_, _, a, b]) =>
    unless n == ``LT.lt || n == ``LE.le do return none
    let some w ← width a | return none
    -- `x < y`, or `x ≤ y`
    let strict := (n == ``LT.lt) != neg
    let (x, y) := if neg then (b, a) else (a, b)
    let iw := lowIx w i
    let lin (x : Expr) : Bool := !x.containsFVar i.fvarId! || (solveFor? x i w).isSome
    unless lin x && lin y do return none
    let before (x : Expr) := num w (linExpr (x.replace fun t => if t == iw then some (bSub w iw (litW w 1)) else none) w)
    let prev := if strict then ltE (before x) (before y) else leE (before x) (before y)
    -- a bound on the index itself: `x` may be a sum, or its lower part
    let whole := if !y.containsFVar i.fvarId! then #[leE (wordNat i) (num w y)] else #[]
    return some (#[prev, leE (num w x) (num w y)] ++ whole)
  | _ => return none

/-- A literal bound on the index above 32: from there on a summary is cheaper than the iterations. -/
def longCount (b : Expr) : Bool :=
  (b.find? fun e => e.isAppOfArity ``LE.le 4 && (offNat? e.appArg!).any (fun n => decide (32 ≤ n))).isSome
where
  offNat? (e : Expr) : Option Nat := natLit? e <|> if e.isAppOfArity ``BitVec.toNat 2 then wordLit? e.appArg! else none

/-- Words that a value is shifted by, in these values. -/
def shiftWords (es : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut todo := es; let mut n := 0
  while !todo.isEmpty && n < 2000 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    if let .app .. := e then
      if e.isAppOfArity ``HShiftLeft.hShiftLeft 6 && !e.hasLooseBVars then
        for x in ← smallVars e.appArg! do unless out.contains x do out := out.push x
      todo := todo ++ e.getAppArgs
  return out

/-- Find a plan by trial runs. The state is as before afterwards. If there is no plan because a side condition was not shown: the words
that the registers of the loop are shifted by, since a bound on a power of two is known once its exponent is, or the condition that an
address depends on. `literal`: also for a loop whose number of iterations is a short literal, which is unrolled otherwise (`LoopLater.lean` asks). -/
def planOnce (w : WPv) (h last len : Nat) (literal : Bool := false) : X (Option Plan × Option Want) := do
  let lctx ← getLCtx
  let outer (e : Expr) (ok : Array Expr := #[]) : Bool := !e.hasMVar && !e.hasAnyFVar fun f => !lctx.contains f && !ok.contains (.fvar f)
  let goal (w : WPv) : X MVarId := return (← mkFreshExprSyntheticOpaqueMVar w.expr).mvarId!
  let saved ← Meta.saveState; let st ← get
  let probing (b : Bool) : X Unit := modify fun s => { s with probing := b, asked := {} }
  let cs := listElems w.C
  let moving ← IO.mkRef (#[] : Array Expr)
  let act : X (Option Plan) := do
    -- 1. what changes
    probing true
    let plan ← IO.mkRef (none : Option Plan)
    let conds ← IO.mkRef 0
    let out ← probe h last len (← goal w) fun w' cs' => do
      conds.modify (· + cs'.size)
      unless w'.E == w.E do throwError "the exclusive monitor changes"
      let mut steps := (w.r.getAppArgs.zip w'.r.getAppArgs).map fun (a, b) => growth? a b
      let mut stores := #[]
      for (c, c') in cs.zip (listElems w'.C) do
        let some new := newStores c c' | throwError "stores"
        match new with
        | #[] => stores := stores.push none
        | #[(o, s, _)] =>
          unless outer o do throwError "place of a store"
          stores := stores.push (some { off := o, bytes := (byteAt.szOf s).getD 0, sz := s : Store })
        | _ => throwError "several stores to a segment"
      if let some p ← plan.get then
        steps := (steps.zip p.steps).map fun (a, b) => meet (some { width := 64, by_ := 0 }) a b
        unless (stores.zip p.stores).all (fun (a, b) => a.map (·.off) == b.map (·.off) && a.map (·.bytes) == b.map (·.bytes)) do
          throwError "stores differ"
      plan.set (some { steps, stores, vals := stores.map fun _ => none, invs := #[] })
    let some p0 ← plan.get | return none
    moving.set <| (w.r.getAppArgs.zip p0.steps).filterMap fun (x, d) => if d == some { width := 64, by_ := 0 } then none else some x
    let decided := out == 0 || (← conds.get) == 0
    let mut p := p0
    /- registers and stores of an arrival at the head against the plan; `sure`: the invariants are known, so everything must be shown -/
    let compare (p : Plan) (i : Expr) (w1 w' : WPv) (sure : Bool) : X (Array (Option Step)) := do
      unless w'.E == w1.E do throwError "the exclusive monitor changes"
      let mut steps := p.steps
      for ((a, b), k) in (w1.r.getAppArgs.zip (w'.r.getAppArgs)).zipIdx do
        if let some d := p.steps[k]! then
          if a != b || d.by_ != 0 then
            unless growth? a b (some d) == some d do
              -- a literal at the start doesn't tell the width: it shows after an iteration
              let v := partWidth b
              let again := if v < d.width && (part? v w.r.getAppArgs[k]!).isSome then some { width := v, by_ := d.by_ % 2 ^ v } else none
              steps := steps.set! k again
      for (s?, c1, c') in p.stores.zip ((listElems w1.C).zip (listElems w'.C)) do
        let some new := newStores c1 c' | throwError "stores"
        match s?, new with
        | none, #[] => pure ()
        | some s, #[(o, sz, _)] =>
          unless sz == s.sz do throwError "stores of two sizes"
          let some b := offWord? s.off | throwError "place of a store"
          if let some a := offWord? o then
            if linConst? (wSub a (wAdd b (wMul (wordLit s.bytes) i))) == some 0 then continue
          -- offsets from a part of a register need the bounds
          if sure then
            if let (none, _) ← (omegaProve (natEq o (natAdd s.off (natMul s.bytes (wordNat i))))).run #[] then
              throwError "stores are not next to each other"
        | _, _ => throwError "stores differ"
      return steps
    -- 2. conditions
    let cands ← IO.mkRef (#[] : Array Expr)
    for round in [0:6] do
      cands.set #[]
      let steps ← IO.mkRef p.steps
      let p1 := p
      let out ← p1.inside w false fun i _ _ w1 => do
        probe h last len (← goal w1) fun w' cs' => do
          let new ← compare p1 i w1 w' false
          steps.modify fun s => (p1.steps.zip (s.zip new)).map fun (o, a, b) => meet o a b
          for c in cs' do
            unless c.containsFVar i.fvarId! do
              unless outer c do throwError "a condition on data: {c}"
              continue
            let some bs ← boundsFrom c i | throwError "a condition that gives no bound: {c}"
            for b in bs do
              if outer b #[i] then
                let b ← mkLambdaFVars #[i] b
                unless (← cands.get).contains b do cands.modify (·.push b)
      if out == 0 then return none
      if (← steps.get) == p.steps then break
      if round == 5 then throwError "registers"
      p := { p with steps := ← steps.get }
    -- a loop whose number of iterations is a literal is unrolled
    if !literal && decided && (← cands.get).all (!·.hasFVar) && !(← cands.get).any longCount then return none
    probing false
    let mut invs := #[]
    for b in ← cands.get do
      let ((some _), _) ← (omegaProve (mkApp b (wordLit 0)).headBeta).run #[]
        | a64Log fun _ => return s!"loop {h}: not at the start: {← ppExpr b}"
          continue
      invs := invs.push b
    -- 3. invariants and values
    for _ in [0:invs.size + 1] do
      let p1 := { p with invs }
      let bad ← IO.mkRef (#[] : Array Expr)
      let vals ← IO.mkRef (none : Option (Array (Option Expr)))
      discard <| p1.inside w false fun i _ _ w1 => do
        withLocalDeclsDND (invs.map fun b => (`hinv, (mkApp b i).headBeta)) fun _ => do
          probe h last len (← goal w1) fun w' _ => do
            for b in invs do
              if let (none, _) ← (omegaProve (mkApp b (wAdd i (wordLit 1))).headBeta).run #[] then
                unless (← bad.get).contains b do bad.modify (·.push b)
            unless (← bad.get).isEmpty do return
            if let (none, _) ← (omegaProve (noWrap i)).run #[] then throwError "the index may wrap"
            unless (← compare p1 i w1 w' true) == p1.steps do throwError "registers"
            for (d, x) in p1.steps.zip w'.r.getAppArgs do
              if d.isNone then unless outer x #[i] do throwError "a register depends on its value before"
            let mut vs := #[]
            for (c1, c') in (listElems w1.C).zip (listElems w'.C) do
              match newStores c1 c' with
              | some #[(_, _, v)] =>
                unless outer v #[i] do throwError "a stored value depends on earlier iterations"
                vs := vs.push (some (← mkLambdaFVars #[i] v))
              | _ => vs := vs.push none
            if let some old ← vals.get then unless old == vs do throwError "values differ"
            vals.set (some vs)
      let b ← bad.get
      if b.isEmpty then
        let some vs ← vals.get | throwError "no way back"
        return some { p1 with vals := vs }
      a64Log fun _ => return s!"loop {h}: not kept by an iteration: {← b.mapM fun e => return toString (← ppExpr e)}"
      invs := invs.filter (!b.contains ·)
    throwError "invariants"
  let r ← tryCatchRuntimeEx (do let r ← act; return Except.ok r) fun ex => return .error (← ex.toMessageData.toString)
  let wanted := (← get).want; let tab := (← get).tabOpen
  saved.restore; set { st with tabOpen := tab.map fun (xs : Array Expr) => xs.filter fun x => outer x }
  match r with
  | .ok p =>
    if let some p := p then
      a64Log fun _ => return s!"loop {h}: steps {repr p.steps} invariants {← p.invs.mapM fun e => return toString (← ppExpr e)}"
    return (p, none)
  | .error m => a64Log fun _ => return s!"loop {h}: no summary: {m}"
                let split : Option Want ← match wanted with
                  | none => pure none
                  | some (.cond p) => pure (if outer p then some (.cond p) else none)
                  | some _ => do
                    let xs ← shiftWords (← moving.get)
                    pure (if xs.isEmpty then none else some (.vars xs))
                -- after this split there may be a plan
                if split.isNone then modify fun s => { s with hopeless := h :: s.hopeless }
                return (none, split)

/-- `planOnce`, and once more with the rules for long tables if a load from a table had no bound. Not if a word from before the loop that is in
the address has few values: such a loop is unrolled, and the path is split there. -/
def planLoop (w : WPv) (h last len : Nat) (literal : Bool := false) : X (Option Plan × Option Want) := do
  let st ← get
  modify fun s => { s with tabOpen := none }
  let r ← planOnce w h last len literal
  let some xs := (← get).tabOpen | return r
  if r.1.isSome || r.2.isSome then return r
  for x in xs do
    if (← (omegaProve (← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[x], mkNatLit 72])).run #[]).1.isSome then return r
  set { st with tabLong := true }
  try planOnce w h last len literal finally modify fun s => { s with tabLong := st.tabLong }

/-- `Same` for contents that agree one by one, `hs` proves `∀ j, a.get j = b.get j`. -/
def sameList (as bs hs : List Expr) : MetaM Expr := do
  let nil ← mkListLit (mkConst ``Mm) []
  let mut p := mkConst ``True.intro; let mut A := nil; let mut B := nil
  for (a, b, h) in (as.zip (bs.zip hs)).reverse do
    let t := .forallE `j (mkConst ``Nat) (mkApp3 (mkConst ``Eq [1]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) (mkApp2 (mkConst ``Mm.get) a (.bvar 0)) (mkApp2 (mkConst ``Mm.get) b (.bvar 0))) .default
    p := mkApp4 (mkConst ``And.intro) t (mkApp2 (mkConst ``Same) A B) h p
    A ← mkAppM ``List.cons #[a, A]; B ← mkAppM ``List.cons #[b, B]
  return p
def sameRefl (a : Expr) : Expr :=
  .lam `j (mkConst ``Nat) (mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) (mkApp2 (mkConst ``Mm.get) a (.bvar 0))) .default

/-- Equal words, by linear arithmetic or after simplification. -/
def wordEq (a b : Expr) : Y Expr := do
  if a == b then return ← mkEqRefl a
  if let some h ← linEq? a b then return h
  let ra ← sv a; let rb ← sv b
  if ra.expr == rb.expr then return ← mkEqTrans (← ra.getProof) (← mkEqSymm (← rb.getProof))
  let some h ← omegaProve (natEq (wordNat a) (wordNat b)) | throwError "not equal: {a} and {b}"
  mkAppM ``BitVec.eq_of_toNat_eq #[h]

def regsEq (r r' : Expr) : Y Expr := do
  let a := r.getAppArgs; let b := r'.getAppArgs
  let hs ← (a.zip b).mapM fun (x, y) => wordEq x y
  return mkAppN (mkConst ``regs_congr) (a ++ b ++ hs)

def convE (w : WPv) (r' C' hr hC h : Expr) : MetaM Expr :=
  mkNamed ``WP.conv [(`E, w.E), (`G, w.G), (`r, w.r), (`r', r'), (`pc, w.pc), (`f, w.f), (`C, w.C), (`C', C'), (`Q, w.Q), (`hr, hr), (`hC, hC), (`h, h)]

/-- What to do at the head of a loop. -/
inductive Head where
  /-- the new goal is any iteration -/
  | summary (g : MVarId)
  /-- this must be known first -/
  | split (w : Want)
  | none

/-- Summarise the loop at the head of which the goal is, if there is one. -/
def startLoop (g : MVarId) (w : WPv) (h : Nat) : X Head := g.withContext do
  unless w.r.isAppOfArity ``regs 33 do return .none
  let some (last, len) ← lastBranch? h | return .none
  if (← get).unroll.contains (h, last) || (← get).hopeless.count h ≥ 3 then return .none
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let t0 ← IO.monoMsNow
  let (p?, split?) ← planLoop w h last len
  let t1 ← IO.monoMsNow
  a64Log fun _ => return s!"plan {h} {last} {t1 - t0} ms"
  let some p := p? | do
    if let some x := split? then return .split x
    modify fun s => { s with unroll := (h, last) :: s.unroll }; return .none
  let cs := listElems w.C
  let act : Y MVarId := do
    let S ← p.inside w true fun i fl ts w1 => do
      let mut b := w1.expr
      for v in p.invs.reverse do b ← mkArrow (mkApp v i).headBeta b
      mkLambdaFVars #[i] (← mkForallFVars (#[fl] ++ ts) b)
    let at_ (i : Expr) := (mkApp S i).headBeta
    let stepTy ← withLocalDeclD `i wordTy fun i => do
      let ih := mkApp3 (mkConst ``Again) (mkNatLit h) (mkNatLit last) (← mkArrow (noWrap i) (at_ (wAdd i (wordLit 1))))
      mkForallFVars #[i] (.forallE `again ih (at_ i) .default)
    let m ← mkFreshExprSyntheticOpaqueMVar stepTy
    let z := wordLit 0
    let rs := w.r.getAppArgs
    let any := (rs.zip p.steps).filterMap fun (x, d) => (Step.any? d).bind fun v => if v == 64 then some x else (parts? (64 - v) x).map (·.1)
    let hs ← p.invs.mapM fun b => do
      let some h ← omegaProve (mkApp b z).headBeta | throwError "invariant at the start"
      return h
    let pf := mkAppN (mkApp2 (mkConst ``count_up) S m) (#[w.f] ++ any ++ hs)
    let gs := p.stores.mapIdx fun k s? => match s?, p.vals[k]! with
      | some s, some v => genE s v
      | _, _ => z
    let w0 ← p.state w z any gs
    let mut same := []
    for (c, k) in cs.zipIdx do
      same := (match p.stores[k]! with
        | none => sameRefl c
        | some s => mkAppN (mkConst ``fill_zero) #[s.off, natMul s.bytes (wordNat z), gs[k]!, mkApp (mkConst ``Mm.get) c,
            mkExpectedPropHint (rfl' (mkConst ``Nat) (mkNatLit 0)) (natEq (natMul s.bytes (wordNat z)) (mkNatLit 0))]) :: same
    -- the state after 0 iterations as `S` states it: sums are not in normal form there
    let some w0' := wp? (← instantiateForall' (at_ z) (#[w.f] ++ any) p.invs.size) | throwError "state"
    let _ := w0
    let hC ← sameList cs.toList (listElems w0'.C).toList same.reverse
    g.assign (← convE w w0'.r w0'.C (← regsEq w.r w0'.r) hC pf)
    return m.mvarId!
  let (m, _) ← act.run #[]
  let mut names := [`i, `again, `fl] ++ (p.names.map (·.1)).toList ++ p.invs.toList.map fun _ => `hinv
  let (_, g) ← m.introN names.length names
  loopStat.modify fun s => { s with used := h :: s.used }
  return .summary g
where
  instantiateForall' (e : Expr) (xs : Array Expr) (n : Nat) : MetaM Expr := do
    let mut e ← instantiateForall e xs
    for _ in [0:n] do e := e.bindingBody!
    return e

/-- In the run without summaries: this path is at the head of a loop again after a condition in it was open, so the number of iterations is
not known. Whether the loop has a summary and may take more than `unrollLimit` iterations, alone or together with those before it. If not, the run goes on as before. -/
def summaryDue (g : MVarId) (w : WPv) (h : Nat) : X Bool := g.withContext do
  let some b := (← get).due | return false
  let some (last, len) ← lastBranch? h | return false
  unless h ≤ b && b ≤ last && w.r.isAppOfArity ``regs 33 do return false
  modify fun s => { s with due := none }
  let n := (← asked.get).getD b 0
  if n ≥ 4 then return false
  asked.modify (·.insert b (n + 1))
  loopStat.modify fun s => { s with trials := s.trials + 1 }
  let p ← match ← planLoop w h last len with
    | (some p, _) => pure p
    | (none, some (.vars _)) => return true
    | _ => return false
  let before := ((← get).passed.filter (·.1 != b)).foldl (fun k x => k * x.2) 1
  for v in p.invs do
    let (``LE.le, #[_, _, _, m]) := (mkApp v (wordLit 0)).headBeta.getAppFnArgs | continue
    let mut k := unrollLimit
    unless (← (omegaProve (leE m (mkNatLit k))).run #[]).1.isSome do continue
    -- a closer bound, by halves
    while k > 1 do
      unless (← (omegaProve (leE m (mkNatLit (k / 2)))).run #[]).1.isSome do break
      k := k / 2
    if before * k > unrollLimit then return true
    modify fun s => { s with passed := (b, k) :: s.passed.filter (·.1 != b) }
    return false
  return true

/-- The stores of iteration `i` on top of the records before it: one more record, with the proof. -/
partial def growRecs? (c i : Expr) : Y (Option (Expr × Expr)) := do
  let rec split (c : Expr) : Array (Expr × Expr × Expr) × Expr := match c.getAppFnArgs with
    | (``Mm.wr, #[o, s, v, c']) => let (a, b) := split c'; (#[(o, s, v)] ++ a, b)
    | _ => (#[], c)
  let (new, c0) := split c
  let (``Mm.base, #[f]) := c0.getAppFnArgs | return none
  let (``recs, #[off, sE, n, F, f0]) := f.getAppFnArgs | return none
  let some flds := F.listLit? | return none
  unless n == wordNat i && flds.2.length == new.size do return none
  let some s := natLit? sE | return none
  let some hi ← omegaProve (noWrap i) | return none
  let at_ := natAdd off (natMul s (wordNat i))
  let mut eq ← mkEqRefl c0
  for ((o, sz, x), t) in (new.zip flds.2.toArray).reverse do
    let #[d, _, v] := t.getAppArgs | return none
    let some ho ← omegaProve (natEq o (natAdd at_ d)) | return none
    let hv ← wordEq x (mkApp v i).headBeta
    eq ← mkCongr (← mkCongr (← mkCongrFun (← mkCongrArg (mkConst ``Mm.wr) ho) sz) hv) eq
  let new := mkApp (mkConst ``Mm.base) (mkAppN (mkConst ``recs) #[off, sE, wordNat (wAdd i (wordLit 1)), F, f0])
  let all := mkApp2 (mkConst ``List.all [0]) (mkConst ``Fld) F |> fun e => mkApp e (.lam `t (mkConst ``Fld)
    (mkApp2 (mkConst ``Nat.ble) (natAdd (mkApp (mkConst ``Fld.d) (.bvar 0)) (mkApp (mkConst ``Size.bytes) (mkApp (mkConst ``Fld.sz) (.bvar 0)))) sE) .default)
  let hF := mkExpectedPropHint boolRfl (← mkEq all (mkConst ``true))
  let hs := mkExpectedPropHint boolRfl (← mkEq (mkApp2 (mkConst ``Nat.ble) (mkNatLit 1) sE) (mkConst ``true))
  let pf ← withLocalDeclD `j (mkConst ``Nat) fun j => do
    let h1 ← mkCongrFun (← mkCongrArg (mkConst ``Mm.get) eq) j
    let h2 := mkAppN (mkConst ``recs_next) #[off, sE, i, F, f0, hF, hs, hi, j]
    let some (_, l, _) := (← inferType h1).eq? | throwError "records"
    mkLambdaFVars #[j] (← mkExpectedTypeHint (← mkEqTrans h1 (mkExpectedPropHint h2 (← mkEq ((← inferType h1).appArg!) (mkApp2 (mkConst ``Mm.get) new j)))) (← mkEq l (mkApp2 (mkConst ``Mm.get) new j)))
  return some (new, pf)

/-- One store on top of the filled part `fill off (s * i) (gen s v) f0`: the filled part of the next iteration, with the proof. -/
def grow? (c i : Expr) : Y (Option (Expr × Expr)) := do
  if hasRecs c then return ← growRecs? c i
  let (``Mm.wr, #[o, sz, x, c']) := c.getAppFnArgs | return none
  let (``Mm.base, #[f]) := c'.getAppFnArgs | return none
  let (``fill, #[off, n, g, f0]) := f.getAppFnArgs | return none
  let (``gen, #[sE, v]) := g.getAppFnArgs | return none
  let some s := natLit? sE | return none
  unless n == natMul s (wordNat i) && byteAt.szOf sz == some s do return none
  let some ho ← omegaProve (natEq o (natAdd off (natMul s (wordNat i)))) | return none
  let some hi ← omegaProve (noWrap i) | return none
  let hv ← wordEq x (mkApp v i).headBeta
  let new := mkApp (mkConst ``Mm.base) (mkApp4 (mkConst ``fill) off (natMul s (wordNat (wAdd i (wordLit 1)))) g f0)
  return some (new, mkAppN (mkConst ``fill_store) #[off, sE, o, i, x, sz, v, f0, ← mkEqRefl sE, hv, ho, hi])

/-- The index in the hypothesis of a loop. -/
def indexOf (ih : Expr) : MetaM Expr := do
  let (``Again, #[_, _, p]) := ih.getAppFnArgs | throwError "loop"
  let .forallE _ hw _ _ := p | throwError "loop"
  let (``LT.lt, #[_, _, n, _]) := hw.getAppFnArgs | throwError "loop"
  let (``HAdd.hAdd, #[_, _, _, _, x, _]) := n.getAppFnArgs | throwError "loop"
  let (``BitVec.toNat, #[_, i]) := x.getAppFnArgs | throwError "loop"
  return i

/-- The goal is at the head again: it follows from the hypothesis of the loop. -/
def closeLoop (g : MVarId) (w : WPv) (ih : LocalDecl) : X Unit := g.withContext do
  let ty ← instantiateMVars ih.type
  let i ← indexOf ty
  let act : Y Unit := do
    let rs := w.r.getAppArgs
    let mut e := ty.appArg!
    let mut pf := ih.toExpr
    repeat
      let .forallE n d b _ := e | break
      let x ← match n with
        | `fl => pure w.f
        | .str .anonymous s =>
          if let some k := if s.startsWith "t" then (s.drop 1).toNat? else none then
              match tyWidth? d with
              | some 64 => pure rs[k]!
              | some v => match parts? (64 - v) rs[k]! with
                | some (hi, _) => pure hi
                | none => throwError "register"
              | none => throwError "register"
          else prove d
        | _ => prove d
      pf := mkApp pf x; e := b.instantiate1 x
    let some w' := wp? e | throwError "loop"
    unless w'.E == w.E do throwError "the exclusive monitor changes"
    let mut same := []
    for (c, c') in (listElems w.C).zip (listElems w'.C) do
      if c == c' then same := sameRefl c :: same else
        let some (new, h) ← grow? c i | do
          -- numerals may be written in two ways
          if ← withReducibleAndInstances (isDefEq c c') then same := sameRefl c :: same; continue
          throwError "the contents after an iteration: {c}"
        unless new == c' || (hasRecs c && (← withReducibleAndInstances (isDefEq new c'))) do throwError "the contents after an iteration: {new}, not {c'}"
        same := h :: same
    g.assign (← convE w w'.r w'.C (← regsEq w.r w'.r) (← sameList (listElems w.C).toList (listElems w'.C).toList same.reverse) pf)
  discard <| act.run #[]
where
  prove (d : Expr) : Y Expr := do
    let some h ← omegaProve d | throwError "not shown for the next iteration: {d}"
    return h

/-- The run has left the loop: stores of the last iteration join the filled part, and the index is what the facts say it is. The new
goal, and the equation for the index. -/
def leaveLoop (g : MVarId) (w : WPv) (ih : LocalDecl) : X (MVarId × Option FVarId) := g.withContext do
  let i ← indexOf (← instantiateMVars ih.type)
  let mut g := g
  let act : Y (Option (Expr × Expr)) := do
    let mut same := []; let mut cs := []; let mut new := false
    for c in listElems w.C do
      match ← grow? c i with
      | some (c', h) => cs := c' :: cs; same := h :: same; new := true
      | none => cs := c :: cs; same := sameRefl c :: same
    unless new do return none
    return some (← mkListLit (mkConst ``Mm) cs.reverse, ← sameList (listElems w.C).toList cs.reverse same.reverse)
  if let (some (C', hC), _) ← act.run #[] then
    let m ← mkFreshExprSyntheticOpaqueMVar { w with C := C' }.expr
    g.assign (← convE w w.r C' (← mkEqRefl w.r) hC m)
    g := m.mvarId!
  -- the index at the end
  let mut eq? : Option (Expr × Expr) := none
  let mut invs := #[]
  if i.isFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail || d.userName.eraseMacroScopes != `hinv then continue
      let ty ← instantiateMVars d.type
      unless ty.containsFVar i.fvarId! do continue
      invs := invs.push d.fvarId
      if eq?.isSome then continue
      let (_, #[_, _, a, b]) := ty.getAppFnArgs | continue
      unless a.isAppOfArity ``BitVec.toNat 2 && b.isAppOfArity ``BitVec.toNat 2 do continue
      let (some va, some vb) := (natLit? a.appFn!.appArg!, natLit? b.appFn!.appArg!) | continue
      for k in if ty.isAppOf ``LT.lt then [1, 0] else [0] do
        let T? := if va == vb then (solveFor? (bSub va (bAdd va a.appArg! (litW va k)) b.appArg!) i va).map (upE va)
          else if a.appArg! == i && vb < 64 then some (upE vb (linExpr (bSub vb b.appArg! (litW vb k)) vb)) else none
        let some T := T? | continue
        if let (some h, _) ← (omegaProve (natEq (wordNat i) (wordNat T))).run #[] then
          eq? := some (← mkEq i T, ← mkAppM ``BitVec.eq_of_toNat_eq #[h]); break
  g ← g.tryClear ih.fvarId
  let some (e, h) := eq? | return (g, none)
  for f in invs.reverse do g ← g.tryClear f
  let (f, g') ← (← g.assert `hend e h).intro1P
  return (g', some f)

end Arm64.Prove
