import Arm64.Prove.Attr
/-!
A contract that walks through rounds, evaluated as far as a path has come.

Some contracts say what a loop does by a recursive definition: a state, a step, and a test whether to go on. The code computes the same step in
its own words, round after round. Unfolded, such a contract is one term with all its rounds nested, and no normal form compares that with the
values of the code. Here it is evaluated from the outside in instead, and only as far as the facts of the path decide it:
- a conditional between cases, or an `or` in front of later rounds, is replaced by one side if the facts decide its condition. If not, and the
  other side goes on to later rounds (it mentions a recursive definition), it stays whole, and nothing inside it is looked at: the rounds that the
  path hasn't seen are never unfolded.
- a number that the contract computes is replaced by the word of the code that has the same value. Which word that is, is guessed: both are
  computed on a few made-up inputs. The guess is then proved, as a closed theorem about one round: words from the round before are plain
  unknowns in it, and what a name of this round stands for is a hypothesis. All rounds and all ways out of the loop use that theorem.

Nothing here knows the machine. `Walk` has what a tool must supply: its words, a decision procedure for conditions, and a prover for one equation
between numbers. Nothing here is trusted either: every replacement carries a proof.
-/
namespace Arm64.Prove
open Lean Meta

/-- A fact that a run by rounds keeps for itself: the precondition as the contract states it, or what a name stands for. A definition of its own, so
that linear arithmetic and the truth tables don't take it for a fact about the inputs. -/
def Held (p : Prop) : Prop := p

theorem Held.mk {p : Prop} (h : p) : Held p := h
theorem Held.out {p : Prop} (h : Held p) : p := h
theorem Held.step {p q : Prop} (h : Held p) (e : p = q) : Held q := e ▸ h
theorem case_yes {α : Sort u} {c : Prop} {d : Decidable c} (a b : α) (h : c = True) : (if c then a else b) = a := by subst h; simp
theorem case_no {α : Sort u} {c : Prop} {d : Decidable c} (a b : α) (h : c = False) : (if c then a else b) = b := by subst h; simp
theorem or_yes (a b : Bool) (h : (a = true) = True) : (a || b) = true := by simp [of_eq_true h]
theorem or_no (a b : Bool) (h : (a = true) = False) : (a || b) = b := by cases a <;> simp_all
theorem Or_yes (a b : Prop) (h : a = True) : (a ∨ b) = True := by subst h; simp
theorem Or_no (a b : Prop) (h : a = False) : (a ∨ b) = b := by subst h; simp

namespace Rounds

/-- What the evaluation needs from a tool. -/
structure Walk where
  /-- words of the code, the ones to prefer first -/
  words : Array Expr
  /-- a proof of `c = True` or of `c = False` -/
  decide : Expr → MetaM (Option (Bool × Expr))
  /-- a proof of an equation between numbers, whose variables are all that the context has -/
  prove : Expr → MetaM (Option Expr)
  /-- recursive definitions of the contract: what mentions one speaks of later rounds -/
  later : NameSet
  simp : Simp.Context
  procs : Simp.SimprocsArray
  /-- a line for a trace -/
  log : (Unit → MetaM String) → MetaM Unit := fun _ => return

/-- Equations between a number of the contract and a word that are proved, as closed statements; `none`: not proved. -/
initialize proved : IO.Ref (Std.HashMap Expr (Option Name)) ← IO.mkRef {}

def width? (e : Expr) : MetaM (Option Nat) := do
  let ty ← whnfR (← inferType e)
  unless ty.isAppOfArity ``BitVec 1 do return none
  return ty.appArg!.nat? <|> ty.appArg!.rawNatLit?

def numOf (n : Nat) (e : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit n) e

/-- What the names stand for: name, value, and the fact that says so. -/
def names : MetaM (Array (Expr × Expr × Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Held 1 do continue
    let some (_, x, v) := ty.appArg!.eq? | continue
    if x.isFVar && !v.containsFVar x.fvarId! then out := out.push (x, v, d.toExpr)
  return out

/-- `p` with names in place of what they stand for, and the proof that it is the same. A test that sets flags speaks of the sum itself, the contract of
its name. -/
def withNames (p : Expr) : MetaM (Expr × Expr) := do
  let mut q := p
  let mut pr ← mkEqRefl p
  for (x, v, h) in (← names).reverse do
    unless v.isApp && (q.find? (· == v)).isSome do continue
    let f ← withLocalDeclD `y (← inferType x) fun y => mkLambdaFVars #[y] (q.replace fun t => if t == v then some y else none)
    let new := (mkApp f x).headBeta
    let e ← mkEq x v
    pr ← mkEqTrans pr (mkExpectedPropHint (← mkCongrArg f (← mkEqSymm (mkApp2 (mkConst ``Held.out) e h))) (← mkEq q new))
    q := new
  return (q, pr)

/-- A made-up number of `w` bits, the same on every run. -/
def madeUp (k i w : Nat) : Nat := Id.run do
  let mut x := (k + 1) * 0x9E3779B97F4A7C15 + (i + 1) * 0xD1B54A32D192ED03
  let mut r := 0
  for _ in [0:(w + 63) / 64] do
    x := (x ^^^ (x >>> 29)) * 0xBF58476D1CE4E5B9 % 2 ^ 64
    x := (x ^^^ (x >>> 32)) * 0x94D049BB133111EB % 2 ^ 64
    r := r * 2 ^ 64 + (x ^^^ (x >>> 29))
  return r % 2 ^ w

def samples : Nat := 8

/-- A closed number by the kernel's evaluator. -/
def number? (e : Expr) : MetaM (Option Nat) := do
  match ← quickWhnf e with
  | .ok r => return r.rawNatLit? <|> r.nat?
  | .error _ => return none

/-- The words of the context with their values on the made-up inputs. -/
def inputs : MetaM (Array Expr × Array (Array Expr)) := do
  let named ← names
  let mut xs := #[]
  let mut vals : Array (Array Expr) := Array.replicate samples #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some w ← width? d.toExpr | continue
    let mut new := #[]
    if let some (_, v, _) := named.find? (·.1 == d.toExpr) then
      for s in vals do
        let some n ← number? (numOf w (v.replaceFVars xs s)) | break
        new := new.push n
      if new.size < samples then continue
    else new := (Array.range samples).map fun k => madeUp k xs.size w
    xs := xs.push d.toExpr
    vals := (vals.zip new).map fun (s, n) => s.push (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n))
  return (xs, vals)

/-- The values of a number on the made-up inputs. `none` if they can't be computed, or if they tell little: a number with few values can be equal
to another one by chance. -/
def values (xs : Array Expr) (vals : Array (Array Expr)) (e : Expr) : MetaM (Option (List Nat)) := do
  let mut out := []
  for s in vals do
    let t := e.replaceFVars xs s
    if t.hasFVar then return none
    let some n ← number? t | return none
    out := n :: out
  if out.eraseDups.length < 4 then return none
  return some out

/-- `a.toNat` for a word `a` that is no variable: the words that a statement speaks of as numbers only. -/
partial def unknowns (e : Expr) : Array Expr := Id.run do
  let mut todo := #[e]; let mut out := #[]
  while !todo.isEmpty do
    let t := todo.back!; todo := todo.pop
    if t.isAppOfArity ``BitVec.toNat 2 && !t.appArg!.isFVar && !t.hasLooseBVars then
      unless !t.hasFVar || out.contains t.appArg! do out := out.push t.appArg!
      continue
    match t with
    | .app f a => todo := (todo.push f).push a
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  return out

/-- `t = w.toNat` for a number `t` of the contract and a word `w`, by a closed theorem about one round. `all`: words that `t` speaks of as numbers
are unknowns in it, whatever they are made of. -/
def equalAs? (cx : Walk) (t w : Expr) (all : Bool) : MetaM (Option Expr) := do
  let some n ← width? w | return none
  let goal := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) t (numOf n w)
  let plain := (collectFVars {} t).fvarSet
  -- what the names of this round stand for; the names that `t` speaks of are plain unknowns
  let mut hyps : Array (Expr × Expr) := #[]
  let mut seen := (collectFVars {} goal).fvarSet
  for (x, v, h) in (← names).reverse do
    unless seen.contains x.fvarId! && !plain.contains x.fvarId! do continue
    hyps := hyps.push (← instantiateMVars (← inferType h), h)
    for y in (collectFVars {} v).fvarIds do seen := seen.insert y
  -- words that the contract speaks of as numbers become unknowns too, if nothing else is said about what they are made of
  let us := if all then unknowns t else #[]
  let sub (ys : Array Expr) (e : Expr) : Expr := e.replace fun a => match us.findIdx? (· == a) with | some i => some ys[i]! | none => none
  let (stmt, args) ← withLocalDeclsD (← us.mapM fun u => do let ty ← inferType u; return (`u, fun _ => pure ty)) fun ys => do
    let goal := sub ys goal
    let hs := hyps.map fun (p, h) => (sub ys p, h)
    let mut used : CollectFVars.State := collectFVars {} goal
    for (p, _) in hs do used := collectFVars used p
    let lctx ← getLCtx
    let mut vars := used.fvarIds
    vars := vars.qsort fun a b => (lctx.get! a).index < (lctx.get! b).index
    let vs := vars.map Expr.fvar
    let body ← hs.foldrM (fun (p, _) b => mkArrow p b) goal
    let stmt ← mkForallFVars vs body
    let back (v : Expr) : Expr := match ys.findIdx? (· == v) with | some i => us[i]! | none => v
    return (stmt, vs.map back ++ hs.map (·.2))
  let stmt ← instantiateMVars stmt
  if stmt.hasFVar || stmt.hasMVar then return none
  match (← proved.get)[stmt]? with
  | some none => return none
  | some (some c) => if (← getEnv).contains c then return some (mkAppN (mkConst c) args)
  | none => pure ()
  let saved ← saveState
  let r ← tryCatchRuntimeEx (withLCtx {} {} do
      let m ← mkFreshExprSyntheticOpaqueMVar stmt
      let mut g := (← m.mvarId!.intros).2
      for _ in hyps do
        let some (x, v, h) := (← g.withContext names)[0]? | break
        let (e, g') ← (← g.assert `e (← g.withContext <| mkEq x v) (mkApp2 (mkConst ``Held.out) (← g.withContext <| mkEq x v) h)).intro1P
        g ← subst g' e
      let h? ← g.withContext <| Core.withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 400000000 }) do
        cx.prove (← instantiateMVars (← g.getType))
      let some h := h? | return none
      g.assign h
      let h ← instantiateMVars m
      if h.hasMVar || h.hasFVar then return none
      return some h) fun _ => return none
  let some h := r | do
    saved.restore
    cx.log fun _ => return s!"not proved: {← ppExpr stmt}"
    proved.modify (·.insert stmt none)
    return none
  cx.log fun _ => return s!"proved: {← ppExpr stmt}"
  let c ← mkAuxTheorem stmt h (zetaDelta := true)
  let some c := c.getAppFn.constName? | return none
  proved.modify (·.insert stmt (some c))
  return some (mkAppN (mkConst c) args)

/-- `equalAs?` with unknowns, which later rounds can use again, or else with all that is known about these words (`x - x / 8` needs it). -/
def equal? (cx : Walk) (t w : Expr) : MetaM (Option Expr) := do
  if let some h ← equalAs? cx t w true then return some h
  if (unknowns t).isEmpty then return none
  equalAs? cx t w false

/-- Numbers of a contract that may be the value of a word. -/
def isNumber (e : Expr) : Bool :=
  e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HMod.hMod 6 || e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HSub.hSub 6 ||
  e.isAppOfArity ``HXor.hXor 6 || e.isAppOfArity ``HAnd.hAnd 6 || e.isAppOfArity ``HOr.hOr 6 || e.isAppOfArity ``HShiftRight.hShiftRight 6 || e.isAppOfArity ``ite 5

/-- A statement of a contract, evaluated as far as the facts go. Also the words that numbers were replaced by. -/
def evaluate (cx : Walk) (e : Expr) : MetaM (Simp.Result × Array Expr) := do
  let (xs, vals) ← inputs
  let mut table : Std.HashMap (List Nat) (Array Expr) := {}
  for w in cx.words do
    let some n ← width? w | continue
    let some v ← values xs vals (numOf n w) | continue
    table := table.alter v fun a => let a := a.getD #[]; some (if a.size < 4 && !a.contains w then a.push w else a)
  let words := table
  cx.log fun _ => return s!"{xs.size} inputs, {cx.words.size} words, {table.size} values"
  let used ← IO.mkRef (#[] : Array Expr)
  -- conditionals that stay whole, and what is made of them
  let stuck ← IO.mkRef ({} : Std.HashSet Expr)
  let asked ← IO.mkRef ({} : Std.HashMap Expr (Option (Bool × Expr)))
  let base := Simp.mkDefaultMethodsCore cx.procs
  let later (e : Expr) : Bool := (e.find? fun t => t.isConst && cx.later.contains t.constName!).isSome
  let simple (α : Expr) : Bool := α.isConstOf ``Nat || α.isAppOf ``BitVec || α.isConstOf ``Int
  -- whether a condition holds, with a proof of `c = True` or `c = False`
  let settle (c : Expr) : SimpM (Option (Bool × Expr)) := do
    let r ← Simp.simp c
    if r.expr.isConstOf ``True then return some (true, ← r.getProof)
    if r.expr.isConstOf ``False then return some (false, ← r.getProof)
    let h? ← match (← asked.get)[r.expr]? with
      | some h? => pure h?
      | none => do
        let h? ← cx.decide r.expr
        cx.log fun _ => return s!"condition {← ppExpr r.expr}: {h?.map (·.1)}"
        asked.modify (·.insert r.expr h?)
        pure h?
    h?.mapM fun (b, h) => do return (b, ← mkEqTrans (← r.getProof) h)
  let whole (e : Expr) : SimpM Simp.Step := do
    stuck.modify (·.insert e)
    return .done { expr := e }
  let pre (e : Expr) : SimpM Simp.Step := do
    if e.hasLooseBVars then return ← base.pre e
    match e.getAppFnArgs with
    | (``ite, #[α, c, d, a, b]) =>
      let rounds := later a || later b
      if rounds || !simple α then
        let us := e.getAppFn.constLevels!
        match ← settle c with
        | some (true, h) => return .visit { expr := a, proof? := some (mkAppN (mkConst ``case_yes us) #[α, c, d, a, b, h]) }
        | some (false, h) => return .visit { expr := b, proof? := some (mkAppN (mkConst ``case_no us) #[α, c, d, a, b, h]) }
        | none => if rounds then return ← whole e
    -- `a || later rounds`
    | (``or, #[a, b]) =>
      if later b then
        match ← settle (← mkEq a (mkConst ``true)) with
        | some (true, h) => return .done { expr := mkConst ``true, proof? := some (mkApp3 (mkConst ``or_yes) a b h) }
        | some (false, h) => return .visit { expr := b, proof? := some (mkApp3 (mkConst ``or_no) a b h) }
        | none => return ← whole e
    | (``Or, #[a, b]) =>
      if later b then
        match ← settle a with
        | some (true, h) => return .done { expr := mkConst ``True, proof? := some (mkApp3 (mkConst ``Or_yes) a b h) }
        | some (false, h) => return .visit { expr := b, proof? := some (mkApp3 (mkConst ``Or_no) a b h) }
        | none => return ← whole e
    | _ => pure ()
    base.pre e
  let logic : List Name := [``and, ``or, ``not, ``And, ``Or, ``Not, ``Eq]
  let post (e : Expr) : SimpM Simp.Step := do
    let st ← stuck.get
    if !st.isEmpty then
      if st.contains e then return .done { expr := e }
      if e.isApp && !(e.getAppFn.constName?.any logic.contains) && e.getAppArgs.any st.contains then
        stuck.modify (·.insert e)
        return .done { expr := e }
    if isNumber e && e.hasFVar && !e.hasLooseBVars && (e.getArg! (if e.isAppOf ``ite then 0 else 2)).isConstOf ``Nat then
      let v? ← values xs vals e
      cx.log fun _ => return s!"number {← ppExpr e}: {v?.map fun v => words.contains v}"
      if let some v := v? then
        for w in (words[v]?).getD #[] do
          let some n ← width? w | continue
          if let some h ← equal? cx e w then
            unless (← used.get).contains w do used.modify (·.push w)
            return .done { expr := numOf n w, proof? := some h }
    base.post e
  let (r, _) ← Simp.main e cx.simp (methods := { base with pre, post })
  return (r, ← used.get)

/-- The words inside a term, the larger ones first: 32 to 64 bits, no literals. A wider product is only on the way to its two halves. `skip`: parts that are not looked at. -/
def wordsIn (es : Array Expr) (skip : Expr → Bool) (max : Nat := 300) : MetaM (Array Expr) := do
  let mut seen : Std.HashSet Expr := {}
  let mut out := #[]
  let mut todo := es
  while !todo.isEmpty do
    let t := todo.back!; todo := todo.pop
    if seen.contains t then continue
    seen := seen.insert t
    match t with
    | .app f a =>
      if skip t then continue
      if !t.hasLooseBVars && t.hasFVar && t.getAppFn.isConst then
        if let some w := (← observing? (width? t)).join then if 32 ≤ w && w ≤ 64 && out.size < max then out := out.push t
      todo := (todo.push f).push a
    | .mdata _ b => todo := todo.push b
    | .lam _ _ b _ => todo := todo.push b
    | _ => pure ()
  return out.qsort fun a b => a.approxDepth > b.approxDepth

end Rounds
end Arm64.Prove
