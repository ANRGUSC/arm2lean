import Arm64.Prove.LoopLater
import Arm64.Prove.Rounds
/-!
The run by rounds: how the executor uses `Rounds.lean`.

- At the head of a loop, each register and each stored value that was computed gets a name, a new word with the fact what it stands for (`Held`). The
  values of a round are then written with the names of the round before, however many rounds came earlier.
- The precondition stays as the contract states it. At each head it is evaluated as far as the path has come. If the contract bounds the number of
  rounds, it becomes `False` one round later, and the path ends there.
- A condition that only selects a value (a carry) stays open: nothing on the way depends on it.
- At the return address the postcondition is evaluated the same way, and what is left of it is about the last round.

It is a fallback for one kind of function: the precondition uses a recursive definition, and the image has a loop. See `a64Go` in `Main.lean`.
-/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

/-- Seconds for a proof without rounds of a function that the run by rounds may help; 0: no limit. Every other function has none, whatever this says. -/
register_option a64.limit : Nat := { defValue := 0, descr := "seconds after which a proof that rounds may help ends its process" }
/-- The messages of a proof with such a limit. `tools/prove` reads the second one. -/
def limitNote : String := "recursive precondition and a loop: this proof has a limit"
def roundsNote : String := "the run by rounds is next"

/-- Whether the run by rounds is on. The tactics at the end of a path look at it. -/
initialize byRounds : IO.Ref Bool ← IO.mkRef false

/-- A value that is only moved: bytes of the input put together or taken out. -/
partial def onlyMoved (e : Expr) : Bool :=
  if e.isFVar || (wordLit? e).isSome || e.isAppOf ``List.getD then true else
  match e.getAppFnArgs with
  | (``HAppend.hAppend, #[_, _, _, _, a, b]) => onlyMoved a && onlyMoved b
  | (``BitVec.setWidth, #[_, _, a]) | (``BitVec.extractLsb', #[_, _, _, a]) => onlyMoved a
  | _ => false

/-- One unknown plus a number: counters and addresses, which the facts bound. -/
def nearWord (e : Expr) : Bool :=
  let (_, s) := (parseLin e).run {}
  s.atoms.size ≤ 1 && s.atoms.all onlyMoved

/-- Values of 32 or 64 bits. -/
def tyIsWord (e : Expr) : Bool := match e.getAppFnArgs with
  | (``ite, #[t, _, _, _, _]) | (``HAdd.hAdd, #[_, _, t, _, _, _]) | (``HSub.hSub, #[_, _, t, _, _, _]) | (``HMul.hMul, #[_, _, t, _, _, _])
  | (``HXor.hXor, #[_, _, t, _, _, _]) | (``HAnd.hAnd, #[_, _, t, _, _, _]) | (``HOr.hOr, #[_, _, t, _, _, _]) | (``HAppend.hAppend, #[_, _, t, _, _, _])
  | (``HShiftLeft.hShiftLeft, #[_, _, t, _, _, _]) | (``HShiftRight.hShiftRight, #[_, _, t, _, _, _]) | (``HDiv.hDiv, #[_, _, t, _, _, _])
  | (``HMod.hMod, #[_, _, t, _, _, _]) | (``Neg.neg, #[t, _, _]) => (tyWidth? t).any (32 ≤ ·)
  | (``BitVec.setWidth, #[_, w, _]) | (``BitVec.signExtend, #[_, w, _]) | (``BitVec.extractLsb', #[_, _, w, _]) | (``BitVec.not, #[w, _])
  | (``BitVec.rotateRight, #[w, _, _]) | (``BitVec.sshiftRight, #[w, _, _]) | (``BitVec.sdiv, #[w, _, _]) => (natLit? w).any (32 ≤ ·)
  | _ => false

theorem upper_add {n k l : Nat} {a b : BitVec n} (ha : a.toNat ≤ k) (hb : b.toNat ≤ l) : (a + b).toNat ≤ k + l := by
  rw [BitVec.toNat_add]; exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add ha hb)
theorem upper_ite {n k l : Nat} {c : Prop} [Decidable c] {a b : BitVec n} (ha : a.toNat ≤ k) (hb : b.toNat ≤ l) : (if c then a else b).toNat ≤ max k l := by
  split
  · exact Nat.le_trans ha (Nat.le_max_left _ _)
  · exact Nat.le_trans hb (Nat.le_max_right _ _)

/-- An upper bound from the operations that a word is made of, whatever its conditions are, if it leaves out the upper half. -/
partial def smallBound (v : Expr) (n : Nat) : MetaM (Option (Nat × Expr)) := do
  let le (k : Nat) := leE (Rounds.numOf n v) (mkNatLit k)
  let both (l : Name) (f : Nat → Nat → Nat) (a b : Expr) : MetaM (Option (Nat × Expr)) := do
    let some (k, ha) ← smallBound a n | return none
    let some (m, hb) ← smallBound b n | return none
    unless f k m + 1 < 2 ^ (n / 2) do return none
    return some (f k m, mkExpectedPropHint (← mkAppM l #[ha, hb]) (le (f k m)))
  match v.getAppFnArgs with
  | (``ite, #[_, c, d, a, b]) => do
    let some (k, ha) ← smallBound a n | return none
    let some (m, hb) ← smallBound b n | return none
    return some (max k m, mkExpectedPropHint (mkAppN (mkConst ``upper_ite) #[mkNatLit n, mkNatLit k, mkNatLit m, c, d, a, b, ha, hb]) (le (max k m)))
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => if let some r ← both ``upper_add (· + ·) a b then return some r
  | _ => pure ()
  let some (k, h) ← (try numberUpper (Rounds.numOf n v) catch _ => pure none) | return none
  if k + 1 < 2 ^ (n / 2) then return some (k, mkExpectedPropHint h (le k)) else return none

/-- Bytes put together. -/
partial def fromBytes (e : Expr) : Bool :=
  match appParts? e with
  | some (_, 8, a, b) => (appParts? a |>.isNone |> fun last => if last then onlyMoved a else fromBytes a) && onlyMoved b
  | _ => false

/-- A whole register that was put together from bytes of the input. It gets its name at once, before anything is computed with it: the contract reads the
same bytes as a number, and from then on both speak of one word. -/
def inputWord (e : Expr) : Bool := (appParts? e).any (fun (m, _, _, _) => m == 56) && fromBytes e

/-- The word that a value holds, without the zeros that a register adds to it: a value of 32 bits is named as one. -/
partial def narrow (v : Expr) : Expr :=
  match v.getAppFnArgs with
  | (``BitVec.setWidth, #[w, m, u]) =>
    match natLit? w, natLit? m with
    | some w, some m =>
      if (wordLit? u).isSome then v
      else if w ≤ m then narrow u
      -- cut off what was added before
      else match u.getAppFnArgs with
        | (``BitVec.setWidth, #[k, _, x]) => if (natLit? k).any (· ≤ m) then narrow x else v
        | _ => v
    | _, _ => v
  | _ => v

/-- Name what was computed (`all`), or only words of the input, the smaller values first, so that a later one is written with the names of the
earlier ones. A small bound that follows from the operations stays known: a name can be the index of a table. -/
def nameValues (g : MVarId) (w : WPv) (all : Bool) : X (MVarId × WPv) := do
  let bases := (collectFVars {} w.G).fvarSet
  let mut g := g; let mut w := w
  for _ in [0:40] do
    -- the operands of an addition that set the flags are not in normal form: a condition is, when it is asked
    let fl := all && (w.f.isAppOf ``subFlags || w.f.isAppOf ``logicFlags)
    let vals := (valuesOf w.r (if fl then w.f else mkConst ``Unit) w.C).filterMap fun v =>
      if inputWord v then some v else if !all then none else
      let v := narrow v
      if v.isFVar || !tyIsWord v || onlyMoved v || v.hasAnyFVar bases.contains || nearWord v then none else some v
    let v? := vals.foldl (init := none) fun (m : Option Expr) v => match m with
      | some u => if v.approxDepth < u.approxDepth then some v else m
      | none => some v
    let some v := v? | break
    let ty ← instantiateMVars (← g.getType)
    let g0 := g
    let (g', w', bound?) ← g0.withContext do
      let α ← inferType v
      let some n ← Rounds.width? v | throwError "width"
      let bound ← smallBound v n
      let new ← withLocalDeclD `n α fun x => do
        withLocalDeclD `hn (mkApp (mkConst ``Held) (← mkEq x v)) fun h => do
          let ty := ty.replace fun t => if t == v then some x else none
          let ty ← match bound with
            | some (k, _) => mkArrow (leE (Rounds.numOf n x) (mkNatLit k)) ty
            | none => pure ty
          mkForallFVars #[x, h] ty
      let m ← mkFreshExprSyntheticOpaqueMVar new
      let pf := mkApp2 m v (mkExpectedPropHint (← mkEqRefl v) (mkApp (mkConst ``Held) (← mkEq v v)))
      g0.assign (match bound with | some (_, h) => mkApp pf h | none => pf)
      let (_, g') ← m.mvarId!.introNP (if bound.isSome then 3 else 2)
      let some w' := wp? (← instantiateMVars (← g'.getType)).consumeMData | throwError "state"
      return (g', w', bound)
    a64Log fun _ => g'.withContext do return s!"rounds: name {← ppExpr (mkFVar ((← getLCtx).decls.toList.reduceOption.reverse[if bound?.isSome then 2 else 1]!).fvarId)} := {← ppExpr v}"
    g := g'; w := w'
  return (g, w)

/-- Which of these definitions are recursive. Lean compiles structural recursion to `brecOn` and the other kinds to a `fix`. (A plain `match` may
use `rec`, which says nothing.) -/
def recursive (defs : Array Name) : MetaM (Array Name) := defs.filterM fun n => do
  let some (.defnInfo d) := (← getEnv).find? n | return false
  return d.value.getUsedConstants.any fun c => match c with | .str _ s => s.startsWith "brecOn" || s == "fix" | _ => false

/-- The simp set for contracts, without rules that open words. -/
def roundSimp (ids : Array Ident) : X (Simp.Context × Simp.SimprocsArray) := do
  if let some c := (← get).ctxs[`rounds]? then return c
  let t ← `(tactic| simp [-Int.natCast_shiftRight, -BitVec.toInt_setWidth, -BitVec.toInt_srem, -BitVec.toInt_add, -BitVec.toInt_sub, -BitVec.toInt_ushiftRight, -BitVec.setWidth_and, -BitVec.setWidth_or, -BitVec.setWidth_xor, -BitVec.setWidth_ushiftRight, -BitVec.toNat_setWidth, -BitVec.toNat_append, -BitVec.toNat_and, -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_not, -BitVec.toNat_shiftLeft, -BitVec.toNat_ushiftRight, -BitVec.toNat_add, -BitVec.toNat_sub, -BitVec.toNat_neg, -BitVec.toNat_mul, -BitVec.extractLsb'_toNat, magicShr, magicExt, quotWidth, iteStep, linAdd, linSub, litFirst, msbLit, joinOr, joinExt, lowMask, extApp, setApp, shrApp, appDiv, appMod, appShr, wireOr, wireAnd, wireApp, wireShl, wireShr, wireRor, wireExt, wireSet, -List.getD_eq_getElem?_getD, -List.headD_eq_head?_getD, List.getD_cons_zero, List.getD_cons_succ, $[$ids:ident],*, a64_val, a64_post, CC2Lean.slice, CC2Lean.le, apply_ite Prod.fst, apply_ite Prod.snd])
  let r ← IO.mkRef none
  let m ← mkFreshExprSyntheticOpaqueMVar (mkConst ``True)
  discard <| (Elab.Tactic.run m.mvarId! do
    let c ← Elab.Tactic.mkSimpContext t (eraseLocal := false)
    r.set (some (c.ctx, c.simprocs))).run'
  let some c ← r.get | throwError "simp context"
  modify fun s => { s with ctxs := s.ctxs.insert `rounds c }
  return c

theorem mask_bit {w : Nat} {x m m' : BitVec w} (i : Nat) (hi : i < w) (h : m = m' ||| BitVec.twoPow w i) :
    (x &&& m = 0#w) ↔ (x.toNat / 2 ^ i % 2 = 0 ∧ x &&& m' = 0#w) := by
  have bit : x.toNat / 2 ^ i % 2 = 0 ↔ x.getLsbD i = false := by
    rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]; simp
  rw [bit]; subst h
  constructor
  · intro e
    have hb : ∀ j, (x.getLsbD j && (m'.getLsbD j || (BitVec.twoPow w i).getLsbD j)) = false := by
      intro j; rw [← BitVec.getLsbD_or, ← BitVec.getLsbD_and, e]; simp
    refine ⟨by have := hb i; simpa [BitVec.getLsbD_twoPow, hi] using this, BitVec.eq_of_getLsbD_eq fun j hj => ?_⟩
    have := hb j; rw [BitVec.getLsbD_and]; revert this
    cases x.getLsbD j <;> cases m'.getLsbD j <;> simp
  · rintro ⟨e1, e2⟩
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hb : (x.getLsbD j && m'.getLsbD j) = false := by rw [← BitVec.getLsbD_and, e2]; simp
    rw [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_twoPow]
    by_cases hij : i = j
    · subst hij; simp [e1]
    · simp [hij]; simpa using hb
theorem mask_done {w : Nat} {x : BitVec w} : (x &&& 0#w = 0#w) ↔ True := by simp

theorem nonzero {w : Nat} {x : BitVec w} (h : 1 ≤ x.toNat) : ¬ x = 0#w := by rintro rfl; simp at h

/-- `p`, which says that up to eight bits of a word are all 0 (`x &&& m = 0`) or not, as a statement about these bits of its number. -/
def bitByBit (p : Expr) : MetaM (Option Simp.Result) := do
  let some (_, a, b) := (p.not?.getD p).eq? | return none
  unless wordLit? b == some 0 do return none
  let (``HAnd.hAnd, #[_, _, _, _, x, m]) := a.getAppFnArgs | return none
  let some k := wordLit? m | return none
  let some w ← Rounds.width? x | return none
  let bits := (List.range w).filter fun i => (k >>> i) % 2 == 1
  if bits.length > 8 then return none
  -- the lowest bit first
  let mut rest := k
  let mut ts : SimpTheorems := {}
  for i in bits do
    let next := rest - 2 ^ i
    let hi ← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit i, mkNatLit w])
    let hm ← decideK (← mkEq (litW w rest) (← mkAppM ``HOr.hOr #[litW w next, mkApp2 (mkConst ``BitVec.twoPow) (mkNatLit w) (mkNatLit i)]))
    ts ← ts.add (.stx `h .missing) #[] (← mkAppM ``propext #[mkAppN (mkConst ``mask_bit) #[mkNatLit w, x, litW w rest, litW w next, mkNatLit i, hi, hm]])
    rest := next
  ts ← ts.add (.stx `h .missing) #[] (← mkAppM ``propext #[mkApp2 (mkConst ``mask_done) (mkNatLit w) x])
  let c ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[ts]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp p c
  return if r.expr == p then none else some r

/-- Facts that a few bits of a word are all 0, or not, as facts about these bits of its number: a contract asks for one bit at a time. -/
def maskFacts : MetaM (Array (Expr × Expr)) := do
  let mut out := #[]
  let named ← Rounds.names
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let mut ty ← instantiateMVars d.type
    let mut fact := d.toExpr
    -- "not 0" is kept as a bound
    if let (``LE.le, #[_, _, one, n]) := ty.getAppFnArgs then
      if natLit? one == some 1 && n.isAppOfArity ``BitVec.toNat 2 then
        let some w ← Rounds.width? n.appArg! | continue
        fact := mkApp3 (mkConst ``nonzero) (mkNatLit w) n.appArg! fact
        ty := mkNot (← mkEq n.appArg! (litW w 0))
    let some (_, a0, _) := (ty.not?.getD ty).eq? | continue
    -- the test may be of a name for the masked word
    if let some (x, v, h) := named.find? (·.1 == a0) then
      let f ← mkLambdaFVars #[x] ty
      fact ← mkEqMP (mkExpectedPropHint (← mkCongrArg f (mkApp2 (mkConst ``Held.out) (← mkEq x v) h)) (← mkEq ty (mkApp f v).headBeta)) fact
      ty := (mkApp f v).headBeta
    let some r ← bitByBit ty | continue
    out := out.push (r.expr, ← mkEqMP (← r.getProof) fact)
  return out

/-- What the evaluation of a contract needs, for the goal with the values `es`. -/
def walkFor (es : Array Expr) (ids : Array Ident) : X Rounds.Walk := do
  let cx ← read
  let (simp, procs) ← roundSimp ids
  let mut from_ := es
  let mut own := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      -- also what the names stand for: a contract may take apart what the code has computed at once
      unless ty.isAppOf ``Env.Ok || ty.isAppOf ``Again || ty.isAppOf ``Held && !ty.appArg!.isAppOf ``Eq || ty.isForall && !ty.isArrow do from_ := from_.push ty
    else if let some n ← Rounds.width? d.toExpr then if 32 ≤ n && n ≤ 64 then own := own.push d.toExpr
  -- values of the image are read at indexes; the reads themselves are no numbers of a contract
  let words ← Rounds.wordsIn from_ fun t => t.isAppOfArity ``Mem.read 3 && !t.appArg!.isApp
  let words := words.filter fun t => (t.find? (·.isAppOf ``Mem.read)).isNone
  return {
    words := own ++ words, simp, procs
    later := (← recursive (ids.map (·.getId))).foldl (·.insert ·) {}
    log := fun s => a64Log fun _ => return s!"{← IO.monoMsNow} rounds: {((← s ()).replace "\n" " ").take 600}"
    decide := fun c => do
      let ask (c : Expr) : MetaM (Option (Bool × Expr)) := do
        match ← (((decideP c).run #[]).run cx).run' {} with
        | (.yes h, _) => return some (true, h)
        | (.no h, _) => return some (false, h)
        | _ => return none
      if let some r ← ask c then return some r
      let masks ← maskFacts
      let asked (c : Expr) : MetaM (Option (Bool × Expr)) := do
        if masks.isEmpty then return none
        withLocalDeclsD (masks.map fun (t, _) => (`hmask, fun _ => pure t)) fun hs => do
          let some (b, h) ← ask c | return none
          return some (b, (← instantiateMVars h).replaceFVars hs (masks.map (·.2)))
      if let some r ← asked c then return some r
      -- the code may have tested what a name stands for, before it had the name
      let mut c' := c
      let mut pr ← mkEqRefl c
      for (x, v, h) in ← Rounds.names do
        unless c.containsFVar x.fvarId! do continue
        let f ← mkLambdaFVars #[x] c'
        c' := (mkApp f v).headBeta
        pr ← mkEqTrans pr (← mkCongrArg f (mkApp2 (mkConst ``Held.out) (← mkEq x v) h))
      if c' == c then return none
      let r ← match ← ask c' with
        | some r => pure (some r)
        | none => asked c'
      let some (b, h) := r | return none
      return some (b, ← mkEqTrans (mkExpectedPropHint pr (← mkEq c c')) h)
    prove := fun p => do
      let g ← mkFreshExprSyntheticOpaqueMVar p
      let quick ← (do
        let saved ← Meta.saveState
        try
          let (gs, _) ← Elab.runTactic g.mvarId! (← `(tactic| first | rfl | simp only [BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_or, BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.mul_comm, Nat.add_comm, Nat.xor_comm, Nat.and_comm, Nat.or_comm]))
          if gs.isEmpty then return some (← instantiateMVars g)
          saved.restore; return none
        catch _ => saved.restore; return none : MetaM (Option Expr))
      if quick.isSome then return quick
      ((omegaProve p).run' #[] |>.run cx).run' {} }

/-- Names of the definitions of the contract of a state. -/
def contractIds (w : WPv) (ownDefs : Name → MetaM (Array Name)) : MetaM (Array Ident) := do
  let c := w.Q.getAppArgs[2]!.constName!
  let v ← getConstInfoDefn c
  let mut defs := #[c]
  for x in v.value.getUsedConstants do for n in ← ownDefs x do unless defs.contains n do defs := defs.push n
  return defs.map fun n => mkIdent n

/-- What the facts say about tests of a few bits that have a name already, as facts about these names: the next branch asks for them. -/
def maskTests (g : MVarId) : X MVarId := g.withContext do
  let mut g := g
  for (x, v, h) in ← Rounds.names do
    unless v.isAppOfArity ``HAnd.hAnd 6 && (wordLit? v.appArg!).isSome do continue
    let some w ← Rounds.width? x | continue
    let zero (y : Expr) : MetaM Expr := mkEq y (litW w 0)
    let some r ← bitByBit (← zero v) | continue
    let f ← withLocalDeclD `y (← inferType x) fun y => do mkLambdaFVars #[y] (← zero y)
    let same ← mkEqTrans (mkExpectedPropHint (← mkCongrArg f (mkApp2 (mkConst ``Held.out) (← mkEq x v) h)) (← mkEq (← zero x) (← zero v))) (← r.getProof)
    let fact? ← match (← (decideP r.expr).run #[]).1 with
      | .yes e => pure (some (← zero x, ← mkOfEqTrue (← mkEqTrans same e)))
      | .no e => pure (some (mkNot (← zero x), ← mkOfEqFalse (← mkEqTrans same e)))
      | .open_ => pure none
    if let some (p, pf) := fact? then g := (← (← g.assert `hbits p pf).intro1P).2
  return g

/-- The precondition, evaluated as far as the path has come. `none`: it is false, and the goal is proved. -/
def premise (g : MVarId) (w : WPv) (ids : Array Ident) : X (Option MVarId) := g.withContext do
  let some d := (← getLCtx).findFromUserName? `hrounds | return g
  let p := (← instantiateMVars d.type).appArg!
  let cx ← walkFor (valuesOf w.r w.f w.C) ids
  let (r, _) ← Rounds.evaluate cx p
  a64Log fun _ => return s!"{← IO.monoMsNow} rounds: premise of size {p.sizeWithoutSharing} now {r.expr.sizeWithoutSharing}"
  if r.expr == p then return g
  let h := mkApp4 (mkConst ``Held.step) p r.expr d.toExpr (← auxThm "premise" (← mkEq p r.expr) (← instantiateMVars (← r.getProof)))
  -- the last round that the premise speaks of: what is left is a fact like any other
  if !r.expr.isConstOf ``False && (r.expr.find? fun t => t.isConst && cx.later.contains t.constName!).isNone then
    let (_, g') ← (← g.assert `hlast r.expr (mkApp2 (mkConst ``Held.out) r.expr h)).intro1P
    return some (← maskTests (← g'.tryClear d.fvarId))
  if r.expr.isConstOf ``False then
    g.assign (← mkFalseElim (← g.getType) (mkApp2 (mkConst ``Held.out) r.expr h))
    return none
  let (_, g') ← (← g.assert `hrounds (mkApp (mkConst ``Held) r.expr) h).intro1P
  return some (← g'.tryClear d.fvarId)

/-- Before an instruction: names for whole words of the input, and for all values before a branch and at the head of a loop. Before a branch the
premise comes next, so that it can speak of the words that the branch is about to test: if the contract has no round after this one, it says how the
test ends. `none`: the path is impossible. -/
def beforeStep (g : MVarId) (w : WPv) (a : Nat) (ownDefs : Name → MetaM (Array Name)) : X (Option MVarId) := do
  let isHead := (← head? a).isSome
  let branches := match ← peek a with | some (.bcond ..) | some (.cbz ..) | some (.tbz ..) => true | _ => false
  let (g, w) ← nameValues g w (isHead || branches)
  if isHead then
    let n := (← get).arrivals.getD a 0
    if n > unrollLimit then throwError "step limit: no end of the rounds in sight"
    modify fun s => { s with arrivals := s.arrivals.insert a (n + 1) }
    a64Log fun _ => return s!"{← IO.monoMsNow} rounds: arrival {n}, {(← g.withContext Rounds.names).size} names"
  unless branches do return g
  premise g w (← contractIds w ownDefs)

/-- The postcondition, evaluated. What is left is about words that are unknowns from here on, with the bounds of the small ones. -/
def conclusion (g : MVarId) (ids : Array Ident) : X (Option MVarId) := g.withContext do
  let p ← instantiateMVars (← g.getType)
  let cx ← walkFor #[p] ids
  let (r, used) ← Rounds.evaluate cx p
  a64Log fun _ => return s!"{← IO.monoMsNow} rounds: conclusion of size {p.sizeWithoutSharing} now {r.expr.sizeWithoutSharing}, {used.size} words"
  if r.expr.isConstOf ``True then
    g.assign (← mkOfEqTrue (← auxThm "conclusion" (← mkEq p r.expr) (← instantiateMVars (← r.getProof)))); return none
  let mut g ← g.replaceTargetEq r.expr (← auxThm "conclusion" (← mkEq p r.expr) (← instantiateMVars (← r.getProof)))
  for u in used.qsort fun a b => a.approxDepth > b.approxDepth do
    if u.isFVar then continue
    g ← g.withContext do
      let ty ← instantiateMVars (← g.getType)
      unless (ty.find? (· == u)).isSome do return g
      let some n ← Rounds.width? u | return g
      let bound ← smallBound u n
      let le (x : Expr) (k : Nat) := leE (Rounds.numOf n x) (mkNatLit k)
      let new ← withLocalDeclD `u (← inferType u) fun x => do
        let ty := ty.replace fun t => if t == u then some x else none
        mkForallFVars #[x] (← match bound with | some (k, _) => mkArrow (le x k) ty | none => pure ty)
      let m ← mkFreshExprSyntheticOpaqueMVar new
      g.assign (match bound with | some (_, h) => mkApp2 m u h | none => mkApp m u)
      return (← m.mvarId!.introNP (if bound.isSome then 2 else 1)).2
  -- the facts of the path have done their work
  let left ← g.withContext do return (collectFVars {} (← instantiateMVars (← g.getType))).fvarSet
  for d in (← g.getDecl).lctx.decls.toList.reduceOption.reverse do
    if d.isImplementationDetail then continue
    if ← g.withContext (isProp d.type) then
      if d.type.isAppOf ``Env.Ok then continue
      unless d.type.hasAnyFVar left.contains do g ← g.tryClear d.fvarId
      if d.type.isAppOf ``Held then g ← g.tryClear d.fvarId
  return some g

/-- Resident memory of this process in MB, 0 where the system does not say. -/
def residentMB : IO Nat := do
  try
    let s ← IO.FS.readFile "/proc/self/statm"
    return (((s.splitOn " ")[1]?.bind (·.toNat?)).getD 0) * 4 / 1024
  catch _ => return 0

/-- Write this and end the process. In a thread of its own, because output of the thread that runs a tactic is kept for its messages, which an ended
process never writes. -/
def endNow (s : String) : IO Unit := do
  let t ← IO.asTask (prio := .dedicated) do
    IO.eprintln s
    (← IO.getStderr).flush
    (IO.Process.exit 1 : IO Unit)
  discard <| IO.wait t

/-- End the process after so many seconds, or when it holds more than 3000 MB, about half of what a proof may use, unless the result is set before. An
interrupt would not do: the linear arithmetic of Lean never looks at one, and what a stopped run held would stay with the next one. -/
def endAfter (secs : Nat) (mb : Nat := 3000) : IO (IO.Ref Bool) := do
  let over ← IO.mkRef false
  discard <| IO.asTask (prio := .dedicated) do
    for _ in [0:secs * 5] do
      if (← over.get) || mb < (← residentMB) then break
      IO.sleep 200
    unless ← over.get do endNow s!"{limitNote}\n{roundsNote}: this proof has reached its limit"
  return over

end Arm64.Prove
