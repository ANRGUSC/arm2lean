import Arm64.Prove.Wire
import Arm64.Prove.Start
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Sync.Mutex
/-!
The symbolic executor: a tactic that applies the rule of each instruction, keeps values in normal
form, decides conditions with the facts in the context and splits the goal where it can't.
Nothing here is trusted. Every step builds a proof that the kernel checks.
-/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

deriving instance ToExpr for Size
deriving instance ToExpr for Cond
deriving instance ToExpr for Sh
deriving instance ToExpr for Ext
deriving instance ToExpr for Opnd
deriving instance ToExpr for Alu
deriving instance ToExpr for Fill
deriving instance ToExpr for Sel
deriving instance ToExpr for Ld
deriving instance ToExpr for Addr
deriving instance ToExpr for Un
deriving instance ToExpr for Flags
deriving instance ToExpr for Instr

/-- Recursive definitions of the contract, if the precondition was opened with them as they stand (`a64_pre`). -/
initialize foldedDefs : IO.Ref (Array Name) ← IO.mkRef #[]
/-- The other definitions of the precondition in that case: these may be unfolded. -/
initialize flatDefs : IO.Ref (Array Name) ← IO.mkRef #[]

/-- The kernel's work of a run, one theorem after another in a task beside the search: an environment that holds the theorems of all paths
that are done (`Chain.add` in `Main.lean`). -/
abbrev Chain := Std.Mutex (Task (Except Exception Environment))

structure Cx where
  image : Image
  imgE : Expr
  sctx : Simp.Context
  procs : Simp.SimprocsArray
  maxSteps : Nat := 200000
  /-- the first error of a path, so that the others stop -/
  failed : IO.Ref (Option Exception)
  /-- in a run with loop summaries: the kernel checks a path as soon as it is done. A run without summaries may still be given up, and
  then its theorems would have been checked for nothing. -/
  chain : Option Chain := none

structure Site where
  i : Instr
  pf : Expr

/-- What a step waits for: a condition to split on, or words to enumerate. -/
inductive Want where
  | cond (p : Expr)
  | vars (xs : Array Expr)
  /-- bounds on the number of a word that conditions ask about again and again -/
  | bounds (t : Expr)

structure ES where
  want : Option Want := none
  fresh : Array (MVarId × FVarId) := #[]
  sites : Std.HashMap Nat Site := {}
  done : Std.HashSet ExprStructEq := {}
  steps : Nat := 0
  paths : Nat := 0
  omegas : Nat := 0
  /-- how often facts that link inputs to others did not settle a condition -/
  dull : Std.HashMap UInt64 Nat := {}
  /-- statements about whole words that are proved, or not (`none`) -/
  words : Std.HashMap Expr (Option Expr) := {}
  /-- how often a condition on this word was decided without bounds; only counted while `loops` -/
  asked : Std.HashMap Expr Nat := {}
  loops : Bool := false
  /-- in a trial run of a loop, which is thrown away: a side condition without a proof is left open instead of ending the run -/
  probing : Bool := false
  /-- the step met a load from a table whose index has no bound by linear arithmetic: the words in the address -/
  tabOpen : Option (Array Expr) := none
  /-- the rules for long tables may prove such a load: only in a second attempt at a step, when no case split is left -/
  tabLong : Bool := false
  /-- summarise loops with an unknown number of iterations -/
  summ : Bool := false
  /-- the goal is the start of an iteration that a summary asks for -/
  atHead : Bool := false
  /-- the goal is the start of an iteration of a loop that follows links -/
  walkHead : Bool := false
  /-- in such a loop: what an arrival at the head showed not to belong to the claim (registers, facts) -/
  misfit : Option (IO.Ref (Array Nat × Array Nat)) := none
  /-- loops that the run is in and that are unrolled -/
  unroll : List (Nat × Nat) := []
  /-- how often each branch was open on this path, and the last branch that was -/
  opens : Std.HashMap Nat Nat := {}
  due : Option Nat := none
  /-- heads of loops for which a trial run on this path has failed, once for each time -/
  hopeless : List Nat := []
  /-- loops on this path that have a summary and are unrolled: a branch in each, and the bound on its iterations -/
  passed : List (Nat × Nat) := []
  /-- how often this path came to the head of each loop after it had unrolled a loop with a summary -/
  turns : Std.HashMap Nat Nat := {}
  /-- the run that goes on unrolling whatever comes after a loop that was unrolled, as before the rule of `LoopLater.lean` -/
  noLater : Bool := false
  nat : Std.HashMap FVarId (Expr × Array FVarId) := {}
  /-- in a thread of its own: the environments of the threads that it started and that are done -/
  envs : Option (Array Environment) := none
  /-- `simp` calls that occur often, elaborated once -/
  ctxs : Std.HashMap Name (Simp.Context × Simp.SimprocsArray) := {}

abbrev X := ReaderT Cx (StateRefT ES MetaM)

def rfl' (ty a : Expr) (u : Level := 1) : Expr := mkApp2 (mkConst ``Eq.refl [u]) ty a
def boolRfl : Expr := rfl' (mkConst ``Bool) (mkConst ``true)

/-- `p` holds by evaluation of its instance in the kernel. -/
def decideK (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp3 (mkConst ``of_decide_eq_true) p inst boolRfl

/-- As `decideK`, but the kernel evaluates it first, so that a false claim is an error here. -/
def decideChecked (p : Expr) : MetaM Expr := do
  let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
  let e := mkApp2 (mkConst ``Decidable.decide) p inst
  let r ← ofExceptKernelException (← quickWhnf e)
  unless r.isConstOf ``true do throwError "not true: {p}"
  return mkApp3 (mkConst ``of_decide_eq_true) p inst boolRfl

def site (a : Nat) : X (Option Site) := do
  if let some s := (← get).sites[a]? then return some s
  let c ← read
  let some i := instr c.image (BitVec.ofNat 64 a) | return none
  let lhs := mkApp2 (mkConst ``instr) c.imgE (wordLit a)
  let p ← mkEq lhs (← mkAppM ``Option.some #[toExpr i])
  let pf ← mkAuxLemma [] p (← decideK p)
  let s := { i, pf := mkConst pf }
  modify fun st => { st with sites := st.sites.insert a s }
  return some s

/-! ### Structural evaluation -/

def structural : NameSet := [``oval, ``aluv, ``aluf, ``ccf, ``Ld.val, ``Alu.val, ``Alu.flags, ``Sh.val, ``Ext.val, ``Sel.val, ``Size.trunc, ``bfv, ``ones,
  ``unv, ``rev16Val, ``rev32Val, ``revVal, ``byte, ``wide, ``wide128, ``divv, ``czb, ``rdf, ``ael, ``lo, ``up, ``low, ``resR].foldl (·.insert ·) {}

def finLit? (e : Expr) : MetaM (Option Nat) := do
  match (← getOfNatValue? e ``Fin) with
  | some (v, _) => return some v
  | none => return none

def natLit? (e : Expr) : Option Nat := e.rawNatLit? <|> e.nat?

partial def chunkByte? (c j : Expr) : Option Nat := do
  let #[base, size, blocks] := c.getAppArgs | none
  guard (c.isAppOf ``Chunk.mk)
  let _ := base; let _ ← natLit? size
  let j ← natLit? j
  let rec go (e : Expr) (k : Nat) : Option Nat :=
    match e.getAppFnArgs with
    | (``List.nil, _) => some 0
    | (``List.cons, #[_, x, xs]) => if k == 0 then natLit? x else go xs (k - 1)
    | _ => none
  let b ← go blocks (j / 1024)
  return (b >>> (8 * (j % 1024))) % 256

/-- Whether a load has read writable data of the image as the call finds it. Only a hint for the order of work (`a64_run`): nothing
that is proved depends on it. -/
initialize startRead : IO.Ref Bool ← IO.mkRef false
/-- Contents of writable data of the image at the call: the bytes of the ELF, or the unknown `fD k` in the claim for any start data.
The stack is a variable without an argument, a region is a function of its list. -/
def isStartData (f : Expr) : Bool := f.isAppOfArity ``Chunk.byte 1 || (f.getAppFn.isFVar && f.getAppNumArgs == 1)

/-- Byte `j` of a memory content, for literal `j`. -/
partial def byteAt (m : Expr) (j : Nat) : MetaM (Option Expr) := do
  match m.getAppFnArgs with
  | (``Mm.base, #[f]) =>
    if isStartData f then startRead.set true
    let v := (mkApp f (mkNatLit j)).headBeta
    if v.isAppOfArity ``Chunk.byte 2 then
      if let some b := chunkByte? (v.appFn!.appArg!) (v.appArg!) then
        return some (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit b))
    if v.isAppOfArity ``List.getD 4 then
      let mut l := v.getAppArgs[1]!
      for _ in [0:j] do
        if l.isAppOfArity ``List.cons 3 then l := l.appArg! else return some v
      if l.isAppOfArity ``List.cons 3 then return some l.appFn!.appArg!
    return some v
  | (``Mm.wr, #[o, s, v, m']) =>
    let some o := natLit? o | return none
    let some n := szOf s | return none
    if o ≤ j && j < o + n then
      return some (mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit 64) (mkNatLit (8 * (j - o))) (mkNatLit 8) v)
    else byteAt m' j
  | _ => return none
where
  szOf (s : Expr) : Option Nat := match s.constName? with
    | some ``Size.b => some 1 | some ``Size.h => some 2 | some ``Size.w => some 4 | some ``Size.x => some 8 | _ => none

/-- Value of a load at a literal offset, equal by evaluation. -/
partial def loadAt (sz : Expr) (off : Nat) (m : Expr) : MetaM (Option Expr) := do
  let some n := byteAt.szOf sz | return none
  let rec go (m : Expr) : MetaM (Option Expr) := do
    match m.getAppFnArgs with
    | (``Mm.wr, #[o, s, v, m']) =>
      let some o := natLit? o | return none
      let some k := byteAt.szOf s | return none
      if o == off && k == n then return some (mkApp2 (mkConst ``Size.trunc) sz v)
      else if o + k ≤ off || off + n ≤ o then go m'
      else bytes m
    | _ => bytes m
  go m
where
  bytes (m : Expr) : MetaM (Option Expr) := do
    let n := (byteAt.szOf sz).getD 0
    let mut bs := #[]
    for j in [0:n] do
      let some b ← byteAt m (off + j) | return none
      bs := bs.push b
    -- all literal: one number
    let lits := bs.map fun b => if b.isAppOfArity ``BitVec.ofNat 2 then natLit? b.appArg! else none
    if lits.all (·.isSome) then
      return some (wordLit (lits.foldr (fun b a => b.get! + 256 * a) 0))
    let mut v := bs[n - 1]!
    for k in [1:n] do v := bvAppend (8 * k) 8 v bs[n - 1 - k]!
    return some (if n == 8 then v else bvSet 64 (8 * n) v)

def markDone (e : Expr) : X Expr := do
  modify fun s => { s with done := s.done.insert ⟨e⟩ }; return e

partial def listLen? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``List.nil, _) => some 0
  | (``List.cons, #[_, _, xs]) => (listLen? xs).map (· + 1)
  | (``List.map, #[_, _, _, xs]) => listLen? xs
  | _ => none

partial def natEval (e : Expr) : Option Nat :=
  if let some n := natLit? e then some n else
  match e.getAppFnArgs with
  | (``HMul.hMul, #[_, _, _, _, a, b]) => return (← natEval a) * (← natEval b)
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => return (← natEval a) + (← natEval b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => return (← natEval a) - (← natEval b)
  | (``HPow.hPow, #[_, _, _, _, a, b]) => do let b ← natEval b; guard (b ≤ 128); return (← natEval a) ^ b
  | (``List.length, #[_, l]) => listLen? l
  | (``Size.bytes, #[s]) => byteAt.szOf s
  | _ => none

/-- Unfold the vocabulary of the rules down to operations on words. The result is equal by evaluation. -/
partial def ev (e : Expr) : X Expr := do
  if e.isFVar || e.isRawNatLit || e.isConst || e.isSort then return e
  if (← get).done.contains ⟨e⟩ then return e
  let e := e.headBeta
  match e with
  | .mdata _ e => return ← ev e
  | .letE _ _ v b _ => return ← ev (b.instantiate1 (← ev v))
  | .lam .. | .forallE .. => return e
  | .proj .. => match ← reduceProj? e with
    | some e => return ← ev e
    | none => return e
  | _ => pure ()
  let fn := e.getAppFn
  let .const n _ := fn | return e
  let args := e.getAppArgs
  if ← isMatcher n then
    let r ← whnfCore e
    if r == e then return e
    return ← ev r
  if n == ``regs && args.size == 34 then
    let some k ← finLit? args[33]! | throwError "register index {args[33]!}"
    return ← markDone args[k]!
  if n == ``gt && args.size == 2 then
    let some k ← finLit? args[1]! | throwError "register index"
    if k == 32 then return wordLit 0
    return ← ev (mkApp args[0]! args[1]!)
  if n == ``Mm.load && args.size == 3 then
    let off ← ev args[1]!
    if let some o ← evalNat off |>.run then
      if let some v ← loadAt args[0]! o args[2]! then return ← ev v
    return e
  if n == ``ite && args.size == 5 then
    if let some b ← boolCond? args[1]! then
      return ← ev (if b then args[3]! else args[4]!)
    let a ← ev args[3]!; let b ← ev args[4]!
    return mkAppN fn #[args[0]!, args[1]!, args[2]!, a, b]
  if n == ``Flags.c && args.size == 1 then return e
  if n == ``BitVec.ofNat && args.size == 2 then
    if natLit? args[1]! |>.isSome then return e
    if let some k := natEval args[1]! then return mkApp2 fn args[0]! (mkNatLit k)
    return e
  if structural.contains n then
    let args ← args.mapM fun a => do if a.isApp then ev a else pure a
    let e' := mkAppN fn args
    let some r ← delta? e' | return e'
    let r ← whnfCore r.headBeta
    if r == e' then return e'
    return ← ev r
  if n == ``HMul.hMul || n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HPow.hPow then
    if args[0]!.isConstOf ``Nat then if let some k := natEval e then return mkNatLit k
  if n == ``HAppend.hAppend && args.size == 6 then
    -- widths as literals
    let wd (t : Expr) : Option Nat := if t.isAppOfArity ``BitVec 1 then natEval t.appArg! else tyWidth? t
    if let (some k, some m) := (wd args[0]!, wd args[1]!) then
      return bvAppend k m (← ev args[4]!) (← ev args[5]!)
  if arith.contains n then
    return mkAppN fn (← args.mapM fun a => do if a.isApp then ev a else pure a)
  return e
where
  arith : NameSet := NameSet.empty |>.insert ``HAdd.hAdd |>.insert ``HSub.hSub |>.insert ``HMul.hMul |>.insert ``HDiv.hDiv
    |>.insert ``HMod.hMod |>.insert ``HAnd.hAnd |>.insert ``HOr.hOr |>.insert ``HXor.hXor |>.insert ``Complement.complement
    |>.insert ``HShiftLeft.hShiftLeft |>.insert ``HShiftRight.hShiftRight |>.insert ``BitVec.sshiftRight |>.insert ``BitVec.rotateRight
    |>.insert ``BitVec.setWidth |>.insert ``BitVec.signExtend |>.insert ``BitVec.extractLsb' |>.insert ``HAppend.hAppend
    |>.insert ``BitVec.toNat |>.insert ``BitVec.sdiv |>.insert ``BitVec.clz |>.insert ``BitVec.reverse |>.insert ``BitVec.ofBool
    |>.insert ``BitVec.getLsbD |>.insert ``subFlags |>.insert ``addFlags |>.insert ``logicFlags |>.insert ``sbcFlags
    |>.insert ``decide |>.insert ``LE.le |>.insert ``not |>.insert ``and |>.insert ``or |>.insert ``Eq |>.insert ``Bool.toNat
    |>.insert ``BitVec.msb |>.insert ``BEq.beq |>.insert ``bne |>.insert ``clsVal |>.insert ``BitVec.slt |>.insert ``BitVec.sle
  boolCond? (p : Expr) : X (Option Bool) := do
    -- `b = true` for a literal `b`
    let_expr Eq ty a b := p | return none
    if ty.isConstOf ``Bool && b.isConstOf ``true then
      if a.isConstOf ``true then return some true
      if a.isConstOf ``false then return some false
    if ty.isConstOf ``Nat then
      if let some a ← (evalNat a).run then
        if let some b ← (evalNat b).run then return some (a == b)
    return none

/-- Simplify a value. -/
def sv (e : Expr) : X Simp.Result := do
  if e.isFVar || (wordLit? e).isSome then return { expr := e }
  let c ← read
  return (← simp e c.sctx c.procs).1

/-! ### Registers -/

def updName (k : Nat) : Name := Name.mkSimple s!"upd{k}" |> (`Arm64.Prove ++ ·)

/-- The register expression as `upd (upd (regs ..) k v) ..` with evaluated values. Equal by evaluation. -/
partial def evRegs (e : Expr) : X Expr := do
  let e := e.headBeta
  match e.getAppFnArgs with
  | (``regs, _) => return e
  | (``upd, #[r, k, v]) => return mkApp3 (mkConst ``upd) (← evRegs r) k (← ev v)
  | (``st, #[r, k, v]) =>
    if (← finLit? k) == some 32 then evRegs r else evRegs (mkApp3 (mkConst ``upd) r k v)
  | (``awb, #[a, r, r']) =>
    match a.getAppFnArgs with
    | (``Addr.pre, #[rn, d]) | (``Addr.post, #[rn, d]) =>
      evRegs (mkApp3 (mkConst ``upd) r' rn (wAdd (mkApp r rn) d))
    | _ => evRegs r'
  | (``ite, #[_, c, _, a, b]) =>
    match ← ev.boolCond? c with
    | some true => evRegs a
    | some false => evRegs b
    | none => throwError "registers under a condition"
  | _ => throwError "registers {e}"

/-- Normal form `regs ..` of the result of `evRegs`, with a proof. -/
partial def normRegs (e : Expr) : X (Expr × Option Expr) := do
  match e.getAppFnArgs with
  | (``regs, _) => return (e, none)
  | (``upd, #[r, k, v]) =>
    let (r', pr?) ← normRegs r
    let some k' ← finLit? k | throwError "register index"
    let res ← sv v
    let v' ← markDone res.expr
    let args := r'.getAppArgs
    let new := mkAppN r'.getAppFn (args.set! k' v')
    let base := mkAppN (mkConst (updName k')) (args.push v')
    if res.proof?.isNone && pr?.isNone && v == v' then return (new, some base)
    let pv ← match res.proof? with | some p => pure p | none => mkEqRefl v'
    let pr ← match pr? with | some p => pure p | none => mkEqRefl r'
    let h := mkAppN (mkConst ``upd_congr) #[r, r', v, v', k, pr, pv]
    return (new, some (mkApp6 (mkConst ``Eq.trans [1]) (← inferType r') e (mkApp3 (mkConst ``upd) r' k v') new h base))
  | _ => throwError "registers {e}"

def listLits (e : Expr) : MetaM (Array Expr) := do
  let mut e := e; let mut r := #[]
  repeat
    match e.getAppFnArgs with
    | (``List.cons, #[_, x, xs]) => r := r.push x; e := xs
    | (``List.nil, _) => return r
    | _ => throwError "list literal expected: {e}"
  return r

/-- Contents with evaluated values, equal by evaluation. -/
partial def evC (e : Expr) : X Expr := do
  match e.getAppFnArgs with
  | (``List.set, #[_, l, k, m]) =>
    let some k' := natLit? k | throwError "segment index"
    let m' ← evM m
    let xs ← listLits l
    mkListLit (mkConst ``Mm) (xs.set! k' m').toList
  | _ => return e
where
  evM (m : Expr) : X Expr := do
    match m.getAppFnArgs with
    | (``Mm.wr, #[o, s, v, m0]) =>
      let raw := (natLit? o).isNone  -- the second store of STP; then the first one is raw too
      let o := match natEval o with
        | some k => mkNatLit k
        | none => match o.getAppFnArgs with
          | (``HAdd.hAdd, #[t1, t2, t3, i, a, b]) => match natEval b with
            | some k => mkAppN o.getAppFn #[t1, t2, t3, i, a, mkNatLit k]
            | none => o
          | _ => o
      let m0 ← if raw && m0.isAppOf ``Mm.wr then evM m0 else pure m0
      return mkApp4 (mkConst ``Mm.wr) o s (← ev v) m0
    | _ => return m

/-- Simplify the values of the last stores. -/
def normC (e : Expr) (k? : Option Nat) : X (Expr × Option Expr) := do
  let some k := k? | return (e, none)
  let xs ← listLits e
  -- the last two, for STP
  let mut c := xs[k]!; let mut top := #[]
  for _ in [0:2] do
    if let (``Mm.wr, #[o, s, v, m0]) := c.getAppFnArgs then
      top := top.push (o, s, v); c := m0
  let mut cur := c; let mut pr : Option Expr := none
  for (o, s, v) in top.reverse do
    let r ← sv v
    let v' ← markDone r.expr
    let f := mkApp2 (mkConst ``Mm.wr) o s
    pr ← match r.proof?, pr with
      | none, none => pure none
      | some p, none => pure (some (← mkCongrFun (← mkCongrArg f p) cur))
      | p?, some q => do
        let p ← match p? with | some p => pure p | none => mkEqRefl v'
        pure (some (← mkCongr (← mkCongrArg f p) q))
    cur := mkApp2 f v' cur
  let new ← mkListLit (mkConst ``Mm) (xs.set! k cur).toList
  let some p := pr | return (new, none)
  let f ← withLocalDeclD `m (mkConst ``Mm) fun x => do mkLambdaFVars #[x] (← mkListLit (mkConst ``Mm) (xs.set! k x).toList)
  let h ← mkCongrArg f p
  return (new, some (mkApp4 (mkConst ``eqHint) (← inferType e) e new h))

/-- Flags with evaluated values. Equal by evaluation. -/
def evFlags (e : Expr) : X Expr := ev e

partial def normFlags (e : Expr) : X (Expr × Option Expr) := do
  match e.getAppFnArgs with
  | (``ite, #[t, p, i, a, b]) =>
    if a == b then return (a, some (mkApp4 (mkConst ``ite_self [1]) t p i a))
    let (a', ha) ← normFlags a; let (b', hb) ← normFlags b
    if ha.isNone && hb.isNone then return (e, none)
    let g := mkApp3 (mkConst ``ite [1]) t p i
    let ha ← match ha with | some h => pure h | none => mkEqRefl a
    let hb ← match hb with | some h => pure h | none => mkEqRefl b
    return (mkApp2 g a' b', some (← mkCongr (← mkCongrArg g ha) hb))
  | (``logicFlags, #[w, r]) =>
    let r' ← sv r
    if r'.proof?.isSome || r'.expr != r then
      let g := mkApp (mkConst ``logicFlags) w
      return (mkApp g r'.expr, some (← mkCongrArg g (← r'.getProof)))
    return (e, none)
  | (``subFlags, #[w, a, b, _]) =>
    let some wn := natLit? w | return (e, none)
    let ra ← sv a; let rb ← sv b
    if ra.proof?.isSome || rb.proof?.isSome then
      let new := mkApp4 (mkConst ``subFlags) w ra.expr rb.expr (bSub wn ra.expr rb.expr)
      return (new, some (mkApp7 (mkConst ``subFlags_congr) w a ra.expr b rb.expr (← ra.getProof) (← rb.getProof)))
    return (e, none)
  | (``addFlags, #[w, a, b, c, _]) =>
    let some wn := natLit? w | return (e, none)
    if c.isConstOf ``false then
      let rb ← sv b
      if let some k := wordLit? rb.expr then
        if k != 0 && k != 2 ^ (wn - 1) then
          let nb := bNeg wn b
          let h0 ← decideK (← mkAppM ``Ne #[b, litW wn 0])
          let h1 ← decideK (← mkAppM ``Ne #[mkApp2 (mkConst ``BitVec.toNat) w b, ← mkAppM ``HPow.hPow #[mkNatLit 2, ← mkAppM ``HSub.hSub #[w, mkNatLit 1]]])
          let h := mkApp5 (mkConst ``addFlags_neg) w a b h0 h1
          let nb' := litW wn (2 ^ wn - k)
          let ra ← sv a
          let mid := mkApp4 (mkConst ``subFlags) w a nb (bSub wn a nb)
          let new := mkApp4 (mkConst ``subFlags) w ra.expr nb' (bSub wn ra.expr nb')
          let hb ← mkExpectedTypeHint (← mkEqRefl nb') (← mkEq nb nb')
          let h2 := mkApp7 (mkConst ``subFlags_congr) w a ra.expr nb nb' (← ra.getProof) hb
          return (new, some (mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Flags) e mid new h h2))
    return (e, none)
  | _ => return (e, none)

/-- Values that occur in registers, flags and stores. -/
partial def valuesOf (r f C : Expr) : Array Expr := Id.run do
  let mut out := #[]
  if r.isAppOf ``regs then out := r.getAppArgs
  out := flagVals f out
  let mut c := C
  while c.isAppOfArity ``List.cons 3 do
    out := memVals c.appFn!.appArg! out
    c := c.appArg!
  return out.filter fun v => v.isApp && (wordLit? v).isNone
where
  memVals (m : Expr) (out : Array Expr) : Array Expr := Id.run do
    let mut m := m; let mut out := out
    while m.isAppOfArity ``Mm.wr 4 do
      out := out.push m.appFn!.appArg!; m := m.appArg!
    return out
  flagVals (f : Expr) (out : Array Expr) : Array Expr :=
    match f.getAppFnArgs with
    | (``logicFlags, #[_, r]) => out.push r
    | (``subFlags, #[_, a, b, _]) => (out.push a).push b
    | (``addFlags, #[_, a, b, c, _]) => ((out.push a).push b).push c
    | (``sbcFlags, #[_, a, b, c, _]) => ((out.push a).push b).push c
    | (``ite, #[_, _, _, a, b]) => flagVals a (flagVals b (out.push f))
    | _ => out

end Arm64.Prove
