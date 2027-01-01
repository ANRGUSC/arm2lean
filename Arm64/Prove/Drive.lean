import Arm64.Prove.Records
import Arm64.Prove.Recursion
import Arm64.Prove.Exec
import Arm64.Prove.Floor
import Arm64.Prove.TruthTac
import Arm64.Prove.Loop
import Arm64.Prove.Lists
/-! The main loop of the symbolic executor. -/
namespace Arm64.Prove
open Lean Meta Elab Tactic Arm64.Machine

structure WPv where
  E : Expr
  G : Expr
  r : Expr
  pc : Expr
  f : Expr
  C : Expr
  Q : Expr

def wp? (e : Expr) : Option WPv :=
  match e.getAppFnArgs with
  | (``WP, #[E, G, r, pc, f, C, Q]) => some { E, G, r, pc, f, C, Q }
  | _ => none

def WPv.expr (w : WPv) : Expr := mkAppN (mkConst ``WP) #[w.E, w.G, w.r, w.pc, w.f, w.C, w.Q]

/-- A case split that the current step needs. -/
def want (w : Want) {α} (msg : MessageData) : X α := do
  modify fun s => { s with want := some w }; throwError msg

partial def findIte (e : Expr) : Option Expr :=
  (e.find? fun t => t.isAppOfArity ``ite 5).map fun t => t.getAppArgs[1]!

/-- Words in `e` that may be small enough for a case split. -/
def smallVars (e : Expr) : MetaM (Array Expr) := do
  let fs := (collectFVars {} e).fvarIds.map mkFVar
  fs.filterM fun x => do return (← whnfR (← inferType x)).isAppOf ``BitVec

/-- The literal of a sum comes first: the kernel unfolds `x + literal` one successor at a time. -/
theorem toNat_add_flip {w : Nat} (x y : BitVec w) : (x + y).toNat = (y.toNat + x.toNat) % 2 ^ w := by
  rw [BitVec.toNat_add, Nat.add_comm]

theorem bytes_length' (n v : Nat) : (CC2Lean.bytes n v).length = n := by
  induction n generalizing v <;> simp_all [CC2Lean.bytes]

theorem toNat_decide' (p : Prop) [Decidable p] : (decide p).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem toNat_ofBool_decide (p : Prop) [Decidable p] : (BitVec.ofBool (decide p)).toNat = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

/-- New goals of the current step. -/
abbrev Y := StateRefT (Array MVarId) X

theorem shl_le {a n : Nat} (c : Nat) (h : a ≤ n) : a <<< c ≤ n * 2 ^ c := by
  rw [Nat.shiftLeft_eq]; exact Nat.mul_le_mul_right _ h
theorem div_le' {a n : Nat} (c : Nat) (h : a ≤ n) : a / c ≤ n / c := Nat.div_le_div_right h

/-- A number that bounds `e`, with the proof. Words are bounded by their width. -/
partial def upper (e : Expr) (fuel : Nat := 40) : MetaM (Option (Nat × Expr)) := do
  if fuel == 0 then return none
  let up (x : Expr) := upper x (fuel - 1)
  let give (n : Nat) (h : Expr) : MetaM (Option (Nat × Expr)) := do
    if n ≥ 2 ^ 140 then return none
    return some (n, ← mkExpectedTypeHint h (← mkAppM ``LE.le #[e, mkNatLit n]))
  if let some n := e.nat? <|> e.rawNatLit? then return some (n, ← mkAppM ``Nat.le_refl #[e])
  match e.getAppFnArgs with
  | (``BitVec.toNat, #[w, x]) =>
    let some w := w.nat? <|> w.rawNatLit? | return none
    give (2 ^ w - 1) (← mkAppM ``Nat.le_sub_one_of_lt #[← mkAppM ``BitVec.isLt #[x]])
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) =>
    let some (n, h) ← up a | return none
    let some (m, k) ← up b | return none
    give (n + m) (← mkAppM ``Nat.add_le_add #[h, k])
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    let some (n, h) ← up a | return none
    give n (← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.sub_le #[a, b], h])
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    let some (n, h) ← up a | return none
    let some (m, k) ← up b | return none
    give (n * m) (← mkAppM ``Nat.mul_le_mul #[h, k])
  | (``HDiv.hDiv, #[_, _, _, _, a, b]) =>
    let some c := b.nat? | return none
    let some (n, h) ← up a | return none
    give (n / c) (← mkAppM ``div_le' #[b, h])
  | (``HMod.hMod, #[_, _, _, _, a, b]) =>
    let some c := b.nat? | return none
    if c == 0 then return none
    if let some (n, h) ← up a then
      if n < c then return ← give n (← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.mod_le #[a, b], h])
    give (c - 1) (← mkAppM ``Nat.le_sub_one_of_lt #[← mkAppM ``Nat.mod_lt #[a, ← mkDecideProof (← mkAppM ``GT.gt #[b, mkNatLit 0])]])
  | (``HShiftLeft.hShiftLeft, #[_, _, _, _, a, b]) =>
    let some c := b.nat? | return none
    if c > 128 then return none
    let some (n, h) ← up a | return none
    give (n * 2 ^ c) (← mkAppM ``shl_le #[b, h])
  | _ => return none

/-- `a % m` is `a` when `a` cannot reach `m`. -/
simproc_decl modFits ((_ % _ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ _ a b := e | return .continue
  let some c := b.nat? | return .continue
  let some (n, h) ← upper a | return .continue
  unless n < c do return .continue
  let lt ← mkAppM ``Nat.lt_of_le_of_lt #[h, ← mkExpectedTypeHint (← mkDecideProof (← mkAppM ``LT.lt #[mkNatLit n, mkNatLit c])) (← mkAppM ``LT.lt #[mkNatLit n, b])]
  return .visit { expr := a, proof? := some (← mkAppM ``Nat.mod_eq_of_lt #[lt]) }

theorem xor_narrow {w m : Nat} {t : BitVec w} {n : BitVec m} (h : t = n.setWidth w) (hm : m ≤ w) : t.toNat = n.toNat := by
  rw [h, BitVec.toNat_setWidth_of_le hm]
theorem xor_low {w m j : Nat} {t : BitVec w} {n : BitVec m} (h : t.setWidth j = n.setWidth j) (hm : m ≤ j) : t.toNat % 2 ^ j = n.toNat := by
  rw [← BitVec.toNat_setWidth, h, BitVec.toNat_setWidth_of_le hm]
partial def leaves (e : Expr) : Array Expr := match e.getAppFnArgs with
  | (``HXor.hXor, #[_, _, _, _, a, b]) => leaves a ++ leaves b
  | _ => #[e]
/-- An exclusive or with sorted operands in the smallest width that holds them, the lowest `j` bits of it if given. -/
def xorSorted (t : Expr) (w : Nat) (j? : Option Nat) : MetaM (Option (Nat × Expr)) := do
  let ls := leaves t
  if ls.size < 2 || ls.size > 8 then return none
  -- words of one width need no change, and other rules know them as they are
  unless ls.any (·.isAppOfArity ``BitVec.setWidth 3) && !ls.any (fun l => (wordLit? l).isSome) do return none
  let mut m := 1
  let mut xs : Array (Expr × Nat) := #[]
  for l in ls do
    let (x, n) := match l.getAppFnArgs with
      | (``BitVec.setWidth, #[n, _, x]) => match n.nat? with | some n => (x, n) | none => (l, w)
      | _ => (l, w)
    let x' := if n < w then x else l
    let n' := if n < w then n else match wordLit? l with | some k => k.log2 + 1 | none => w
    m := max m n'
    xs := xs.push (x', if n < w then n else w)
  if let some j := j? then m := min m j
  let ys := xs.map fun (x, n) => if n == m then x else match wordLit? x with
    | some k => litW m (k % 2 ^ m)
    | none => match x.getAppFnArgs with
      | (``BitVec.setWidth, #[n0, _, y]) => if n0.nat? == some m && m ≤ n then y else bvSet m n x
      | _ => bvSet m n x
  let ys := ys.qsort Expr.lt
  let mut r := ys[0]!
  for y in ys.extract 1 ys.size do r ← mkAppM ``HXor.hXor #[r, y]
  return some (m, r)
simproc_decl xorNat (BitVec.toNat _) := fun e => do
  let_expr BitVec.toNat _ t := e | return .continue
  unless t.isAppOfArity ``HXor.hXor 6 do return .continue
  let some w ← widthOf? t | return .continue
  let some (m, n) ← xorSorted t w none | return .continue
  if n == t || m > w then return .continue
  let some h ← wireEq? t (bvSet w m n) | return .continue
  let new := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit m) n
  return .visit { expr := new, proof? := some (mkExpectedPropHint (← mkAppM ``xor_narrow #[h, ← leDec m w]) (← mkEq e new)) }
simproc_decl xorMod ((_ % _ : Nat)) := fun e => do
  let_expr HMod.hMod _ _ _ _ a b := e | return .continue
  let_expr BitVec.toNat _ t := a | return .continue
  unless t.isAppOfArity ``HXor.hXor 6 do return .continue
  let some w ← widthOf? t | return .continue
  let some c := b.nat? | return .continue
  let j := c.log2
  unless c == 2 ^ j && 8 ≤ j && j < w do return .continue
  let some (m, n) ← xorSorted t w (some j) | return .continue
  let some h ← wireEq? (bvSet j w t) (bvSet j m n) | return .continue
  let new := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit m) n
  return .visit { expr := new, proof? := some (mkExpectedPropHint (← mkAppM ``xor_low #[h, ← leDec m j]) (← mkEq e new)) }

def natSimp : MetaM (Simp.Context × Simp.SimprocsArray) := do
  let some ext ← getSimpExtension? `bitvec_to_nat | throwError "bitvec_to_nat"
  let mut t ← ext.getTheorems
  t ← t.addConst ``BitVec.msb_eq_decide
  -- quotients of signed words stay whole, see `quotFacts`
  for n in #[``BitVec.toNat_sdiv, ``BitVec.toNat_srem] do t := t.eraseCore (.decl n)
  for n in #[``BitVec.slt, ``BitVec.sle] do t ← t.addDeclToUnfold n
  for n in #[``Nat.one_shiftLeft, ``List.length_map, ``List.length_range, ``List.length_reverse, ``List.length_take, ``List.length_drop, ``bytes_length', ``flat_len, ``pair_or, ``List.length_append, ``List.length_replicate, ``List.length_cons, ``List.length_nil, ``toNat_add_flip, ``toNat_ofBool_decide, ``toNat_decide', ``List.getD_cons_zero, ``List.getD_cons_succ, ``true_or, ``or_true, ``true_and, ``and_true, ``false_or, ``or_false, ``not_true_eq_false, ``not_false_eq_true, ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``toNat_ite, ``toNat_app, ``toNat_ror, ``toNat_pair', ``toNat_up', ``BitVec.extractLsb'_toNat, ``BitVec.toInt_eq_toNat_cond, ``Int.bmod_def] do t ← t.addConst n (prio := 2000)
  for n in #[``Size.bytes, ``Nat.mod_eq_of_lt] do
    if n == ``Size.bytes then t ← t.addDeclToUnfold n
  let ctx ← Simp.mkContext (config := { failIfUnchanged := false }) (simpTheorems := #[t]) (congrTheorems := ← getSimpCongrTheorems)
  let own ← ({} : Simp.Simprocs).add ``maskNat false
  let own ← own.add ``natApp false
  let own ← own.add ``maskRight true
  let own ← own.add ``andMasks true
  let own ← own.add ``orMask true
  let own ← own.add ``modFits true
  let own ← own.add ``litFirst true
  let own ← own.add ``litFirstNat true
  let own ← own.add ``xorNat false
  let own ← own.add ``xorMod false
  return (ctx, #[own, ← Simp.getSimprocs])

initialize registerTraceClass `a64.omega

/-- The facts of the context, read as numbers. -/
def natFacts : Y (List (Expr × Array FVarId)) := do
  let mut out := []
  let (c, procs) ← natSimp
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some e := (← getThe ES).nat[d.fvarId]? then out := e :: out; continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if ty.isAppOf ``Env.Ok || ty.isAppOf ``Below || ty.isAppOf ``Again || ty.isForall && !ty.isArrow then continue
    let (r, _) ← simp ty c procs
    let e ← match r.proof? with
      | some p => mkEqMP p d.toExpr
      | none => pure (mkExpectedPropHint d.toExpr r.expr)
    let e := (e, (collectFVars {} (← instantiateMVars (← inferType e))).fvarIds)
    modifyThe ES fun s => { s with nat := s.nat.insert d.fvarId e }
    out := e :: out
  return out

/-- Bounds of products of two words. -/
def mulFacts (p : Expr) : MetaM (List Expr) := do
  let mut seen : Array Expr := #[]
  let (c, procs) ← natSimp
  let (r, _) ← simp p c procs
  let mut out := []
  let mut todo := #[r.expr]
  let mut n := 0
  while !todo.isEmpty && n < 3000 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    match e with
    | .app .. =>
      if e.isAppOfArity ``HMul.hMul 6 then
        let a := e.appFn!.appArg!; let b := e.appArg!
        if a.isAppOfArity ``BitVec.toNat 2 && b.isAppOfArity ``BitVec.toNat 2 && !seen.contains e then
          seen := seen.push e
          out := (← mkAppM ``mul_bound #[a.appArg!, b.appArg!]) :: out
      todo := todo ++ e.getAppArgs
    | .lam _ _ b _ => todo := todo.push b
    | _ => pure ()
  return out

theorem xor_small {w k : Nat} {x y : BitVec w} (hx : x.toNat < 2 ^ k) (hy : y.toNat < 2 ^ k) : (x ^^^ y).toNat < 2 ^ k := by
  rw [BitVec.toNat_xor]; exact Nat.xor_lt_two_pow hx hy
theorem xor_parity_nat (x y : Nat) : (x ^^^ y) % 2 = (x + y) % 2 := by
  have h := Nat.testBit_xor x y 0
  simp only [Nat.testBit_zero] at h
  have hx := Nat.mod_two_eq_zero_or_one x; have hy := Nat.mod_two_eq_zero_or_one y; have hz := Nat.mod_two_eq_zero_or_one (x ^^^ y)
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> simp only [hx, hy, hz] at h ⊢ <;> first | omega | simp at h
theorem xor_parity {w : Nat} (x y : BitVec w) : (x ^^^ y).toNat % 2 = (x.toNat + y.toNat) % 2 := by
  rw [BitVec.toNat_xor]; exact xor_parity_nat ..
theorem or_small {w k : Nat} {x y : BitVec w} (hx : x.toNat < 2 ^ k) (hy : y.toNat < 2 ^ k) : (x ||| y).toNat < 2 ^ k := by
  rw [BitVec.toNat_or]; exact Nat.or_lt_two_pow hx hy

theorem or_add {w k : Nat} {x y : BitVec w} (hx : x.toNat % 2 ^ k = 0) (hy : y.toNat < 2 ^ k) : (x ||| y).toNat = x.toNat + y.toNat := by
  have h := Nat.div_add_mod x.toNat (2 ^ k)
  rw [hx, Nat.add_zero, Nat.mul_comm, ← Nat.shiftLeft_eq] at h
  rw [BitVec.toNat_or, ← h, ← Nat.shiftLeft_add_eq_or_of_lt hy]
theorem or_add' {w k : Nat} {x y : BitVec w} (hx : x.toNat < 2 ^ k) (hy : y.toNat % 2 ^ k = 0) : (x ||| y).toNat = x.toNat + y.toNat := by
  rw [BitVec.or_comm, or_add hy hx, Nat.add_comm]

/-- Operations on bits of two numbers that occur in `ps`, which are read as numbers already. -/
def bitOps (ps : List Expr) : MetaM (Array (Name × Expr × Expr)) := do
  let mut out := #[]
  let mut todo := ps.toArray
  let mut n := 0
  while !todo.isEmpty && n < 3000 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    if let .app .. := e then
      match e.getAppFnArgs with
      | (``BitVec.toNat, #[_, t]) =>
        match t.getAppFnArgs with
        | (``HXor.hXor, #[_, _, _, _, a, b]) => out := out.push (``xor_small, ← mkAppM ``BitVec.toNat #[a], ← mkAppM ``BitVec.toNat #[b])
        | (``HOr.hOr, #[_, _, _, _, a, b]) => out := out.push (``or_small, ← mkAppM ``BitVec.toNat #[a], ← mkAppM ``BitVec.toNat #[b])
        | _ => pure ()
      | (``HXor.hXor, #[.const ``Nat _, _, _, _, a, b]) => out := out.push (``Nat.xor_lt_two_pow, a, b)
      | (``HOr.hOr, #[.const ``Nat _, _, _, _, a, b]) => out := out.push (``Nat.or_lt_two_pow, a, b)
      | _ => pure ()
      todo := todo ++ e.getAppArgs
  return out.reverse

theorem ite_cases {c : Prop} [Decidable c] (a b : Nat) : (c ∧ (if c then a else b) = a) ∨ (¬c ∧ (if c then a else b) = b) := by
  by_cases h : c <;> simp [h]

theorem ite_cases_int {c : Prop} [Decidable c] (a b : Int) : (c ∧ (if c then a else b) = a) ∨ (¬c ∧ (if c then a else b) = b) := by
  by_cases h : c <;> simp [h]

/-- Both values of the numbers in `p` that are chosen by a condition. -/
def iteFacts (ps : List Expr) : MetaM (List Expr) := do
  let mut seen : Array Expr := #[]
  let mut out := []
  let mut n := 0
  let mut todo := ps.toArray
  while !todo.isEmpty && n < 6000 && out.length < 12 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    if let .app .. := e then
      if let (``ite, #[.const ``Nat _, c, inst, a, b]) := e.getAppFnArgs then
        if !e.hasLooseBVars && !seen.contains e then
          seen := seen.push e
          out := mkAppN (mkConst ``ite_cases) #[c, inst, a, b] :: out
      if let (``ite, #[.const ``Int _, c, inst, a, b]) := e.getAppFnArgs then
        if !e.hasLooseBVars && !seen.contains e then
          seen := seen.push e
          out := mkAppN (mkConst ``ite_cases_int) #[c, inst, a, b] :: out
      todo := todo ++ e.getAppArgs
  return out

theorem wrap_cases {a n m : Nat} (h : a ≤ n) (hn : Nat.blt n (2 * m) = true) : (a < m ∧ a % m = a) ∨ (m ≤ a ∧ a % m = a - m) := by
  rw [Nat.blt_eq] at hn
  by_cases h1 : a < m
  · exact .inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · refine .inr ⟨by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Sums that wrap at most once, as two cases each. -/
def wrapFacts (ps : List Expr) : MetaM (List Expr) := do
  let mut seen : Array Expr := #[]
  let mut out := []
  let mut n := 0
  let mut todo := ps.toArray
  while !todo.isEmpty && n < 6000 && out.length < 5 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    if let .app .. := e then
      if let (``HMod.hMod, #[.const ``Nat _, _, _, _, a, b]) := e.getAppFnArgs then
        if !e.hasLooseBVars && !seen.contains e then
          seen := seen.push e
          if let some m := b.nat? then
            if let some (k, h) ← upper a then
              if k < 2 * m then
                out := (← mkAppM ``wrap_cases #[h, ← mkExpectedTypeHint boolRfl (← mkEq (mkApp2 (mkConst ``Nat.blt) (mkNatLit k) (← mkAppM ``HMul.hMul #[mkNatLit 2, b])) (mkConst ``true))]) :: out
      todo := todo ++ e.getAppArgs
  return out

def oneOf (n : Nat) : Nat → Prop
  | 0 => False
  | k + 1 => n = k ∨ oneOf n k
theorem oneOf_lt {n : Nat} : ∀ {k}, n < k → oneOf n k
  | 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, h => (Nat.lt_succ_iff_lt_or_eq.1 h).elim (fun h => .inr (oneOf_lt h)) .inl
theorem quot_cases {w : Nat} (d : Nat) (hd : Nat.blt 0 d = true) (x : BitVec w) : oneOf ((d * x.toNat) / 2 ^ w) d := by
  apply oneOf_lt
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)]
  exact Nat.mul_lt_mul_of_pos_left x.isLt (by simpa using hd)
theorem inv_mul_neg {w : Nat} (d m x : BitVec w) (h : d * m = -1#w) : (d * (m * x)).toNat = (-x).toNat := by
  rw [← BitVec.mul_assoc, h, BitVec.neg_mul, BitVec.one_mul]
theorem inv_mul {w : Nat} (d m x : BitVec w) (k : BitVec w) (h : d * m = k) : (d * (m * x)).toNat = (k * x).toNat := by
  rw [← h, BitVec.mul_assoc]

/-- Products `m * x` where `m` is, up to the sign, the inverse of a small `d` modulo `2 ^ w`: compilers test divisibility that way.
The fact is `d * (m * x) = ± x`. -/
def inverseFacts (ps : List Expr) : MetaM (List Expr × List Expr) := do
  let mut prods := []
  let mut seen : Array Expr := #[]
  let mut out := []
  let mut n := 0
  let mut todo := ps.toArray
  while !todo.isEmpty && n < 6000 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    if let .app .. := e then
      if e.isAppOfArity ``HMul.hMul 6 && !e.hasLooseBVars && !seen.contains e then
        seen := seen.push e
        let w := (tyWidth? e.getAppArgs[0]!.consumeMData).getD 0
        if let (true, some m) := (w == 32 || w == 64, wordLit? e.appFn!.appArg!) then
          for d in [3:1000:2] do
            let k := d * m % 2 ^ w
            if k == 1 || k == 2 ^ w - 1 then
              let r ← if k == 1 then pure (litW w 1) else mkAppM ``Neg.neg #[litW w 1]
              let eq ← mkExpectedTypeHint (← mkEqRefl (litW w k)) (← mkEq (bMul w (litW w d) (litW w m)) r)
              out := (← if k == 1 then mkAppM ``inv_mul #[litW w d, litW w m, e.appArg!, r, eq] else mkAppM ``inv_mul_neg #[litW w d, litW w m, e.appArg!, eq]) :: out
              prods := (← mkAppM ``BitVec.toNat #[e]) :: prods
              if d ≤ 40 then
                -- which multiple of `2 ^ 32` is in `d * t`
                let h ← mkAppM ``quot_cases #[mkNatLit d, ← mkExpectedTypeHint boolRfl (← mkEq (mkApp2 (mkConst ``Nat.blt) (mkNatLit 0) (mkNatLit d)) (mkConst ``true)), e]
                let quo := (← inferType h).appFn!.appArg!
                let mut ty := mkConst ``False
                for k in [0:d] do ty := mkOr (← mkEq quo (mkNatLit k)) ty
                out := (← mkExpectedTypeHint h ty) :: out
              break
      todo := todo ++ e.getAppArgs
  return (out, prods)

/-- Quotients and remainders of words that occur in `ps`. `pos` proves that a divisor is positive. -/
def quotFacts (ps : List Expr) (pos : Expr → MetaM (Option Expr)) : MetaM (List Expr) := do
  let mut seen : Std.HashSet Expr := {}
  let mut out := []
  let mut todo := ps.toArray
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if let .app .. := e then
      if !e.hasLooseBVars then
        match e.getAppFnArgs with
        | (``BitVec.sdiv, #[w, x, y]) =>
          if (w.nat?.getD 0) ≥ 32 && !(wordLit? y).isSome then
            out := mkApp3 (mkConst ``sdiv_mul_eq) w x y :: out
            if let some h ← pos (← mkAppM ``LT.lt #[toExpr (0 : Int), mkApp2 (mkConst ``BitVec.toInt) w y]) then out := mkApp4 (mkConst ``sdiv_fact') w x y h :: out
        | (``BitVec.srem, #[w, x, y]) =>
          if (w.nat?.getD 0) ≥ 32 && !(wordLit? y).isSome && (e.find? fun t => t.isAppOf ``BitVec.sdiv).isNone && !(ps.any fun p => (p.find? fun t => t.isAppOf ``BitVec.sdiv).isSome) then
            if let some h ← pos (← mkAppM ``LT.lt #[toExpr (0 : Int), mkApp2 (mkConst ``BitVec.toInt) w y]) then out := mkApp4 (mkConst ``sdiv_fact') w x y h :: out
        | (``HDiv.hDiv, #[t, _, _, _, x, y]) =>
          if let some w := tyWidth? t then
            if w ≥ 32 && !(wordLit? y).isSome then out := mkApp3 (mkConst ``udiv_mul_eq) (mkNatLit w) x y :: out
        | _ => pure ()
      todo := todo ++ e.getAppArgs
  return out

def natEq (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) a b
def leE (a b : Expr) : Expr := mkApp4 (mkConst ``LE.le [0]) (mkConst ``Nat) (mkConst ``instLENat) a b
theorem ite_between {c : Prop} [Decidable c] {a b l h : Nat} (h1 : Nat.ble l a = true) (h2 : Nat.ble l b = true) (h3 : Nat.ble a h = true)
    (h4 : Nat.ble b h = true) : l ≤ (if c then a else b) ∧ (if c then a else b) ≤ h := by
  have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; have := Nat.le_of_ble_eq_true h3; have := Nat.le_of_ble_eq_true h4
  split <;> exact ⟨by assumption, by assumption⟩
theorem or_one_cases {w : Nat} (x : BitVec w) (y : BitVec w) (h : y.toNat = 1) : (x ||| y).toNat = 2 * (x.toNat / 2) + 1 := by
  rw [BitVec.toNat_or, h]
  have h1 : (x.toNat ||| 1) / 2 = x.toNat / 2 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_div_two, Nat.testBit_div_two, Nat.testBit_or]; simp [Nat.testBit_succ]
  have h2 : (x.toNat ||| 1) % 2 = 1 := by
    have : (x.toNat ||| 1).testBit 0 = true := by rw [Nat.testBit_or]; simp
    rw [Nat.testBit_zero] at this; exact of_decide_eq_true this
  clear h
  generalize x.toNat ||| 1 = z at *; generalize x.toNat = u at *
  omega

theorem clz_toNat_le {w : Nat} (x : BitVec w) : x.clz.toNat ≤ w := by
  have hw : w % 2 ^ w = w := Nat.mod_eq_of_lt Nat.lt_two_pow_self
  have := BitVec.clz_le (x := x); simpa [BitVec.le_def, hw] using this
/-- Leading zeros of words that occur in `ps`, in steps of a byte. -/
def clzFacts (ps : List Expr) : MetaM (List Expr) := do
  let mut seen : Std.HashSet Expr := {}
  let mut out := []
  let mut todo := ps.toArray
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if let .app .. := e then
      if e.isAppOfArity ``BitVec.clz 2 && !e.hasLooseBVars && (e.appFn!.appArg!.nat?.getD 0) ≥ 32 then
        let x := e.appArg!
        let w := (e.appFn!.appArg!.nat?).getD 0
        out := mkApp2 (mkConst ``clz_toNat_le) (mkNatLit w) x :: out
        for k in 1 :: (List.range (w / 8)).map (8 * · + 8) do
          let p := 2 ^ (w - k)
          let xn ← mkAppM ``BitVec.toNat #[x]; let cn ← mkAppM ``BitVec.toNat #[e]
          let h := mkApp4 (mkConst ``clz_cases) (mkNatLit w) x (mkNatLit k) (← leDec k w)
          out := mkExpectedPropHint h (mkOr (mkAnd (← mkAppM ``LT.lt #[xn, mkNatLit p]) (leE (mkNatLit k) cn)) (mkAnd (leE (mkNatLit p) xn) (← mkAppM ``LT.lt #[cn, mkNatLit k]))) :: out
        if let (``HOr.hOr, #[_, _, _, _, a, b]) := x.getAppFnArgs then
          if wordLit? b == some 1 then out := (← mkAppM ``or_one_cases #[a, b, ← mkExpectedTypeHint (← mkEqRefl (mkNatLit 1)) (← mkEq (← mkAppM ``BitVec.toNat #[b]) (mkNatLit 1))]) :: out
          else if wordLit? a == some 1 then
            pure ()
      todo := todo ++ e.getAppArgs
  return out

theorem clz_pow {w e : Nat} (x : BitVec w) (h : e + x.clz.toNat = w) : x.toNat < 2 ^ e := by
  rcases clz_cases x x.clz.toNat (by omega) with ⟨h1, _⟩ | ⟨_, h1⟩
  · rwa [show w - x.clz.toNat = e by omega] at h1
  · omega
theorem clz_pow' {w e : Nat} (x : BitVec w) (h : e + x.clz.toNat + 1 = w) : 2 ^ e ≤ x.toNat := by
  rcases clz_cases x (x.clz.toNat + 1) (by omega) with ⟨_, h1⟩ | ⟨h1, _⟩
  · omega
  · rwa [show w - (x.clz.toNat + 1) = e by omega] at h1
theorem pow_bounds {e k : Nat} (h : e ≤ k) : 1 ≤ 2 ^ e ∧ 2 ^ e ≤ 2 ^ k := ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by omega) h⟩

/-- Powers of two with an exponent that is not a literal: `omega` doesn't even know that they are positive. -/
def powFacts (ps : List Expr) (le : Expr → MetaM (Option Expr)) : MetaM (List Expr) := do
  let mut clzs := #[]
  for p in ps do
    if let some t := p.find? fun t => t.isAppOfArity ``BitVec.clz 2 && !t.hasLooseBVars then unless clzs.contains t.appArg! do clzs := clzs.push t.appArg!
  let mut seen : Array Expr := #[]
  let mut out := []
  let mut todo := ps.toArray
  let mut n := 0
  while !todo.isEmpty && n < 6000 && seen.size < 6 do
    let e := todo.back!; todo := todo.pop; n := n + 1
    if let .app .. := e then
      if let (``HPow.hPow, #[.const ``Nat _, _, _, _, a, b]) := e.getAppFnArgs then
        if a.nat? == some 2 && b.nat?.isNone && !e.hasLooseBVars && !seen.contains e then
          seen := seen.push e
          let mut found := false
          for k in [5, 6, 8, 31] do
            if found then break
            if let some h ← le (← mkAppM ``LE.le #[b, mkNatLit k]) then
              let h ← mkAppM ``pow_bounds #[h]
              out := (← mkExpectedTypeHint h (mkAnd (← mkAppM ``LE.le #[mkNatLit 1, e]) (← mkAppM ``LE.le #[e, mkNatLit (2 ^ k)]))) :: out
              found := true
          -- the number of bits of a word
          for x in clzs do
            let some w ← widthOf? x | continue
            let c ← mkAppM ``BitVec.toNat #[← mkAppM ``BitVec.clz #[x]]
            if let some h ← le (← mkEq (← mkAppM ``HAdd.hAdd #[b, c]) (mkNatLit w)) then out := (← mkAppM ``clz_pow #[x, h]) :: out
            else if let some h ← le (← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[b, c], mkNatLit 1]) (mkNatLit w)) then out := (← mkAppM ``clz_pow' #[x, h]) :: out
          unless found do out := (← mkExpectedTypeHint (← mkAppOptM ``Nat.one_le_two_pow #[some b]) (← mkAppM ``LE.le #[mkNatLit 1, e])) :: out
      todo := todo ++ e.getAppArgs
  return out

/-- `List.idxOf c l` as the facts name it. -/
def idxOf? (l c : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let same (e : Expr) : Bool := match e.getAppFnArgs with
      | (``List.idxOf, #[_, _, c', l']) => l' == l && (c' == c || ((wordLit? c).isSome && wordLit? c == wordLit? c'))
      | _ => false
    if let some e := d.type.find? same then return some e
    -- `simp` states that the first `c` is inside the list as `c ∈ l`
    if let some (l', c') := member? d.type then
      if l' == l && (c' == c || ((wordLit? c).isSome && wordLit? c == wordLit? c')) then return some (← mkAppM ``List.idxOf #[c', l'])
  return none
where
  member? (t : Expr) : Option (Expr × Expr) := match t.getAppFnArgs with
    | (``Membership.mem, #[_, γ, _, l, c]) => if γ.isAppOf ``List then some (l, c) else none
    | _ => none

/-- What the bytes of a list that facts compare with `c` say about the first `c` in it, if a fact speaks about that. -/
def firstFacts : MetaM (List (Expr × Array FVarId)) := do
  let mut out := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    -- the first byte equal to byte `j` is at `j` or before it: so a fact says it whose equation has replaced the byte
    if let some t := d.type.find? fun (t : Expr) => match t.getAppFnArgs with
        | (``List.idxOf, #[_, _, c, l]) => c.isAppOfArity ``List.getD 4 && c.getArg! 1 == l && !t.hasLooseBVars
        | _ => false then
      let c := t.getArg! 2; let l := t.getArg! 3; let j := c.getArg! 2
      if (natLit? j).isNone && c.appArg!.isAppOf ``BitVec.ofNat then
        let h := mkAppN (mkConst ``idxOf_le) #[l, c, j, ← mkEqRefl c]
        let (cx, procs) ← natSimp
        let (r, _) ← simp (mkOr (leE (← mkAppM ``List.length #[l]) j) (leE t j)) cx procs
        let h ← match r.proof? with | some p => mkEqMP p h | none => pure h
        out := (h, (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds) :: out
    let p := d.type.not?.getD d.type
    if let (none, some (l, c)) := (d.type.not?, idxOf?.member? d.type) then
      if (← inferType c).isAppOf ``BitVec then
        let h ← mkAppM ``Iff.mpr #[← mkAppOptM ``List.idxOf_lt_length_iff #[none, none, none, some l, some c], d.toExpr]
        out := (h, (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds) :: out
    -- a byte that is not 0 is kept as a bound
    if let (``LE.le, #[_, _, one, x]) := d.type.getAppFnArgs then
      if natLit? one == some 1 && x.isAppOfArity ``BitVec.toNat 2 && x.appArg!.isAppOfArity ``List.getD 4 then
        let #[_, l, j, _] := x.appArg!.getAppArgs | continue
        if (natLit? j).isSome then continue
        let some i ← idxOf? l (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 8) (mkNatLit 0)) | continue
        let q := mkOr (leE (← mkAppM ``List.length #[l]) i) (mkNot (natEq j i))
        let h := mkExpectedPropHint (mkAppN (mkConst ``idxOf_ne_zero) #[l, j, d.toExpr]) q
        let (cx, procs) ← natSimp
        let (r, _) ← simp q cx procs
        let h ← match r.proof? with | some p => mkEqMP p h | none => pure h
        out := (h, (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds) :: out
      continue
    let some (_, a, c) := p.eq? | continue
    unless a.isAppOfArity ``List.getD 4 do continue
    let #[_, l, j, _] := a.getAppArgs | continue
    -- `stringFact` has read those at a literal index
    if (natLit? j).isSome then continue
    let some i ← idxOf? l c | continue
    let len ← mkAppM ``List.length #[l]
    let (h, q) := if d.type.not?.isSome then (mkAppN (mkConst ``idxOf_ne) #[l, c, j, d.toExpr], mkNot (natEq j i))
      else (mkAppN (mkConst ``idxOf_le) #[l, c, j, d.toExpr], leE i j)
    let (cx, procs) ← natSimp
    let (r, _) ← simp (mkOr (leE len (if d.type.not?.isSome then i else j)) q) cx procs
    let h ← match r.proof? with | some p => mkEqMP p h | none => pure h
    out := (h, (collectFVars {} (← instantiateMVars (← inferType h))).fvarIds) :: out
  return out

/-- Whether the run with loop summaries is on. The tactics that a run starts at the end of a path look at it, too. -/
initialize withSummaries : IO.Ref Bool ← IO.mkRef false

/-- Linear arithmetic with all facts of the context. Words are read as numbers. -/
def omegaProveIn (p : Expr) (first : List (Expr × Array FVarId)) : Y (Option Expr) := do
  modifyThe ES fun s => { s with omegas := s.omegas + 1 }
  -- debugging: a call that never comes back is the last line
  if (← IO.getEnv "A64OMEGA").isSome then a64Log fun _ => return s!"{← IO.monoMsNow} omega? {((toString (← ppExpr p)).replace "\n" " ").take 220}"
  -- only facts that are linked to the goal through common variables
  let mut known : FVarIdSet := (collectFVars {} (← instantiateMVars p)).fvarSet
  let mut left := first ++ (← natFacts)
  let mut fs : List Expr := []
  if known.isEmpty then fs := left.map (·.1) else
    let mut more := true
    while more do
      more := false
      let mut rest := []
      for (e, vs) in left do
        if vs.isEmpty || vs.any known.contains then
          fs := e :: fs; more := true
          for v in vs do known := known.insert v
        else rest := (e, vs) :: rest
      left := rest
  let fs0 := fs ++ (← mulFacts p)
  let t0 ← IO.monoMsNow
  let hasPow (e : Expr) : Bool := (e.find? fun t => t.isAppOfArity ``HPow.hPow 6 || t.isAppOfArity ``HShiftLeft.hShiftLeft 6).isSome
  let tys ← fs.mapM fun f => do instantiateMVars (← inferType f)
  let fs0 ← if tys.any hasPow || hasPow p then do
      let (c, procs) ← natSimp
      let ps := (← simp p c procs).1.expr :: tys
      let clz ← (← clzFacts ps).mapM fun h => do
        let (q, _) ← simp (← inferType h) c procs
        match q.proof? with | some e => mkEqMP e h | none => pure h
      pure ((← powFacts ps (core (clz ++ fs0) ·)) ++ fs0) else pure fs0
  -- first the facts with few variables
  let r0 ← (do
    if fs.length < 6 then return none
    let mut known : FVarIdSet := (collectFVars {} (← instantiateMVars p)).fvarSet
    let mut near := []
    let all := first ++ (← natFacts)
    for _ in [0:3] do
      for (e, vs) in all do
        if vs.size ≤ 2 && vs.any known.contains && !near.contains e then
          near := e :: near
          for v in vs do known := known.insert v
    if near.length ≥ fs.length || near.isEmpty then return none
    core near p : Y (Option Expr))
  if r0.isSome then return r0
  -- many conditions as numbers: what they are doesn't matter for a sum
  if let some r ← big fs0 p true then return some r
  -- signed values as unknown integers
  let isInt (e : Expr) : Bool := (e.find? fun t => t.isAppOfArity ``BitVec.toInt 2).isSome
  if isInt p then
    let mut raw := []
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if isInt ty then if ← isProp ty then raw := d.toExpr :: raw
    if !raw.isEmpty then
      if let some r ← plain raw p then return some r
  let r ← (do
    if let some r ← normal fs0 p then return some r
    if let some r ← core fs0 p then return some r
    if let some r ← big fs0 p then return some r
    let mut fs := fs0
    let n0 := fs.length
    let (c, procs) ← natSimp
    let ps := (← simp p c procs).1.expr :: (← fs.mapM fun f => do instantiateMVars (← inferType f))
    fs := (← iteFacts ps) ++ fs
    let ops ← bitOps ps
    for (n, a, b) in ops do
      let l? ← if n == ``xor_small then some <$> mkAppM ``xor_parity #[a.appArg!, b.appArg!]
        else if n == ``Nat.xor_lt_two_pow then pure (some (mkApp2 (mkConst ``xor_parity_nat) a b)) else pure none
      if let some l := l? then
        let (q, _) ← simp (← inferType l) c procs
        fs := (← match q.proof? with | some e => mkEqMP e l | none => pure l) :: fs
    -- two fields that do not overlap
    let mut fields := false
    for (n, a, b) in ops do
      if n == ``or_small && ops.size ≤ 6 then
        -- the lowest bit of a literal operand, or a byte boundary
        let lit (x : Expr) : Option Nat := x.nat? <|> (if x.isAppOfArity ``BitVec.toNat 2 then wordLit? x.appArg! else none)
        let ctz := match lit a <|> lit b with
          | some n => if n == 0 then [] else (List.range 64).filter (fun k => n % 2 ^ k == 0 && n % 2 ^ (k + 1) != 0 && k > 0)
          | none => []
        for k in ctz ++ [8, 16, 24, 32, 48] do
          let pw ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
          let low (x : Expr) : MetaM (Expr × Expr) := return (← mkAppM ``LT.lt #[x, mkNatLit (2 ^ k)], ← mkAppM ``LT.lt #[x, pw])
          let high (x : Expr) : MetaM (Expr × Expr) := return (← mkEq (← mkAppM ``HMod.hMod #[x, mkNatLit (2 ^ k)]) (mkNatLit 0), ← mkEq (← mkAppM ``HMod.hMod #[x, pw]) (mkNatLit 0))
          let try' (f : Name) (p q : Expr × Expr) : MetaM (Option Expr) := do
            let some h1 ← core fs p.1 | return none
            let some h2 ← core fs q.1 | return none
            let h ← mkAppM f #[mkExpectedPropHint h1 p.2, mkExpectedPropHint h2 q.2]
            let (q, _) ← simp (← inferType h) c procs
            return some (← match q.proof? with | some e => mkEqMP e h | none => pure h)
          let h? ← match ← try' ``or_add (← high a) (← low b) with
            | some h => pure (some h)
            | none => try' ``or_add' (← low a) (← high b)
          if let some h := h? then fs := h :: fs; fields := true; break
    if let some r ← core fs p then return some r
    if fields then if let some r ← normal fs p then return some r
    -- a rotated word that is small is a multiple of a power of two
    let mut rots : Array (Expr × Nat) := #[]
    let raw := p :: (← (← getLCtx).decls.toList.reduceOption.filterMapM fun d => do
        if d.isImplementationDetail || !(← isProp d.type) then return none else return some (← instantiateMVars d.type))
    let asNat (h : Expr) : MetaM Expr := do
      let (q, _) ← simp (← inferType h) c procs
      match q.proof? with | some e => mkEqMP e h | none => pure h
    let clz ← (← clzFacts raw).mapM (asNat ·)
    if !clz.isEmpty then
      if let some r ← core (clz ++ fs) p 200000 then return some r
    let quots ← quotFacts raw fun p => core fs0 p
    let quots ← quots.mapM fun h => do
      let (q, _) ← simp (← inferType h) c procs
      match q.proof? with | some e => mkEqMP e h | none => pure h
    if !quots.isEmpty then
      let more ← iteFacts (← quots.mapM fun f => do instantiateMVars (← inferType f))
      if let some r ← core (more ++ quots ++ fs) p 200000 then return some r
    let (inv, prods) ← inverseFacts raw
    let inv ← inv.mapM (asNat ·)
    fs := inv ++ fs
    -- such a product is only known by its inverse
    let prods ← prods.mapM fun e => return (← simp e c procs).1.expr
    let core (fs : List Expr) (p : Expr) : MetaM (Option Expr) := if prods.isEmpty then core fs p else hidden prods fs p
    for e in raw do
      if let some t := e.find? fun t => t.isAppOfArity ``BitVec.rotateRight 3 && !t.hasLooseBVars then
        if let some r := t.appArg!.nat? then unless rots.contains (t.appFn!.appArg!, r) do rots := rots.push (t.appFn!.appArg!, r)
    for (y, r) in rots do
      if let some h ← core fs (← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[y], mkNatLit (2 ^ r)]) (mkNatLit 0)) then
        let (c, procs) ← natSimp
        let (q, _) ← simp (← inferType h) c procs
        fs := (← match q.proof? with | some e => mkEqMP e h | none => pure h) :: fs
    if !inv.isEmpty || !rots.isEmpty then
      let w ← wrapFacts (← fs.mapM fun f => do instantiateMVars (← inferType f))
      if let some r ← core (w ++ fs) p then return some r
    if fs.length == n0 && (ops.isEmpty || ops.size > 6) then return none
    for (n, a, b) in ops do
      for k in [1, 4, 8, 16, 24, 32, 48, 64] do
        let lt (x : Expr) : MetaM Expr := mkAppM ``LT.lt #[x, mkNatLit (2 ^ k)]
        let some ha ← core fs (← lt a) | continue
        let some hb ← core fs (← lt b) | continue
        let pw ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]
        let h ← mkAppM n #[← mkExpectedTypeHint ha (← mkAppM ``LT.lt #[a, pw]), ← mkExpectedTypeHint hb (← mkAppM ``LT.lt #[b, pw])]
        fs := h :: fs
        break
    core fs p : MetaM _)
  let t1 ← IO.monoMsNow
  if t1 - t0 > 300 then a64Log fun _ => return s!"omega {t1 - t0} ms {← ppExpr p}"
  return r
where
  /-- As `core`, with all numbers in the normal form of `Floor.lean`. For goals with products, quotients and carries. -/
  normal (fs : List Expr) (p : Expr) : MetaM (Option Expr) := do
    let (c, procs) ← natSimp
    let (q, _) ← simp p c procs
    let tys ← fs.mapM fun f => do instantiateMVars (← inferType f)
    unless hard q.expr || tys.any hard do return none
    a64Log fun _ => return s!"fnf of: {← ppExpr q.expr}"
    let act : FM (Option Expr) := do
      let (p', h) ← fnfTry q.expr
      let mut fs' := []
      for (f, t) in fs.zip tys do
        if (t.find? fun e => e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod || e.isAppOf ``ite).isSome then
          let (t', h) ← fnfTry t
          let f' ← if t' == t then pure f else mkEqMP h f
          fs' := mkExpectedPropHint f' t' :: fs'
        else fs' := f :: fs'
      a64Log fun _ => return s!"fnf goal: {← ppExpr p'}"
      let some r ← core fs' p' | return none
      let r ← mkEqMPR h r
      match q.proof? with
      | some e => return some (mkApp4 (mkConst ``Eq.mpr [0]) p q.expr e r)
      | none => return some r
    try act.run' { upper := fun e => upper e, cuts := findCuts (q.expr :: tys), words := fun e => do
        let (r, _) ← simp e c procs
        if r.expr == e then return none else return some (r.expr, ← r.getProof) } catch ex => do
      a64Log fun _ => return s!"fnf: {← ex.toMessageData.toString}"
      return none
  /-- Whether the normal form may help. -/
  hard (e : Expr) : Bool := (e.find? fun t =>
    match t.getAppFnArgs with
    | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) =>
      match a.nat?, b.nat? with
      | none, none => true
      | some k, _ | _, some k => k > 65536 && 2 ^ k.log2 != k
    | (``ite, #[.const ``Nat _, c, _, _, _]) => (c.find? fun x => x.nat? == some 4294967296 || x.nat? == some 18446744073709551616).isSome
    | _ => false).isSome
  /-- As `core`, where each product with a large number is an unknown number with a bound. -/
  litLe' (a b : Nat) : MetaM Expr := return mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)) (← mkEq (mkApp2 (mkConst ``Nat.ble) (mkNatLit a) (mkNatLit b)) (mkConst ``true))
  big (fs : List Expr) (p : Expr) (ites : Bool := false) : MetaM (Option Expr) := do
    let (c, procs) ← natSimp
    let tys := (← simp p c procs).1.expr :: (← fs.mapM fun f => do instantiateMVars (← inferType f))
    let mut ts : Array Expr := #[]
    let mut hs := []
    let mut todo := tys.toArray
    let mut seen : Std.HashSet Expr := {}
    while !todo.isEmpty do
      let e := todo.back!; todo := todo.pop
      if seen.contains e then continue
      seen := seen.insert e
      if let .app .. := e then
        if let (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) := e.getAppFnArgs then
          let k := (a.nat? <|> b.nat?).getD 0
          if !ites && k > 65536 && 2 ^ k.log2 != k && !e.hasLooseBVars then
            ts := ts.push e
            if let some (n, h) ← upper e then
              hs := mkExpectedPropHint h (leE e (mkNatLit n)) :: hs
            continue
        if let (``ite, #[.const ``Nat _, d, i, a, b]) := e.getAppFnArgs then
          if let (some x, some y) := (a.nat?, b.nat?) then
            if !e.hasLooseBVars then
              ts := ts.push e
              let h := mkApp5 (mkConst ``ite_between) d i a b (mkNatLit (min x y))
              let h := mkApp4 h (mkNatLit (max x y)) (← litLe' (min x y) x) (← litLe' (min x y) y) (← litLe' x (max x y))
              let h := mkApp h (← litLe' y (max x y))
              hs := mkExpectedPropHint h (mkAnd (leE (mkNatLit (min x y)) e) (leE e (mkNatLit (max x y)))) :: hs
              continue
        todo := todo ++ e.getAppArgs
    if ts.isEmpty || (ites && ts.size < 4) || ts.size > (if ites then 40 else 6) then return none
    hidden ts.toList (hs ++ fs) p
  /-- As `core`, where the terms `ts` are unknown numbers. -/
  hidden (ts : List Expr) (fs : List Expr) (p : Expr) : MetaM (Option Expr) := do
    let (c, procs) ← natSimp
    let (q, _) ← simp p c procs
    let mut ty := q.expr
    for f in fs do ty ← mkArrow (← instantiateMVars (← inferType f)) ty
    let mut args : Array Expr := #[]
    for t in ts do
      ty := .forallE `t (mkConst ``Nat) (← kabstract ty t) .default
      args := args.push t
    let goal ← mkFreshExprSyntheticOpaqueMVar ty
    let (_, g) ← goal.mvarId!.introN (ts.length + fs.length)
    let r ← g.withContext do core [] (← g.getType) 200000
    let some r := r | return none
    g.assign r
    let h := mkAppN (← instantiateMVars goal) (args.reverse ++ fs.reverse.toArray)
    return some (match q.proof? with | some e => mkApp4 (mkConst ``Eq.mpr [0]) p q.expr e h | none => h)
  /-- Without any rewriting. -/
  plain (fs : List Expr) (p : Expr) : MetaM (Option Expr) := do
    let saved ← Meta.saveState
    try
      let m ← mkFreshExprMVar p
      let known := (← m.mvarId!.getDecl).lctx
      let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
      g.withContext do
        let new := (← getLCtx).foldl (init := []) fun l d => if known.contains d.fvarId then l else d.toExpr :: l
        Omega.omega (new ++ fs) g {}
      return some (← instantiateMVars m)
    catch _ => saved.restore; return none
  core (fs : List Expr) (p : Expr) (beats : Nat := 20000) : MetaM (Option Expr) := do
    let saved ← Meta.saveState
    let body : MetaM (Option Expr) := do
      let m ← mkFreshExprMVar p
      let (c, procs) ← natSimp
      let (g?, _) ← simpTarget m.mvarId! c procs
      let some g := g? | return some (← instantiateMVars m)
      let known := (← g.getDecl).lctx
      let some g ← g.falseOrByContra | return some (← instantiateMVars m)
      g.withContext do
        let new := (← getLCtx).foldl (init := []) fun l d => if known.contains d.fvarId then l else d.toExpr :: l
        Core.withCurrHeartbeats <| withTheReader Core.Context (fun c => { c with maxHeartbeats := beats * 1000 }) do
          let lctx ← getLCtx
          let fs := if fs.isEmpty then lctx.foldl (init := []) fun l d => if d.isImplementationDetail || new.any (·.fvarId! == d.fvarId) then l else d.toExpr :: l else fs
          Omega.omega (new ++ fs) g {}
      return some (← instantiateMVars m)
    let handler (ex : Exception) : MetaM (Option Expr) := do
      trace[a64.omega] "{ex.toMessageData}"
      saved.restore
      return none
    tryCatchRuntimeEx body handler

/-- `omegaProveIn`. With loop summaries, a long proof becomes a lemma of its own. Such a proof uses many of its parts more than once. When the
kernel meets two copies of one, it can compare them part by part along every way through them, and then it does not come back. The name of a lemma
is compared at once. Without summaries the proofs stay in place, as they were. -/
def omegaProve (p : Expr) : Y (Option Expr) := do
  let h? ← match ← omegaProveIn p [] with
    | some h => pure (some h)
    | none => do
      -- what the bytes of a list say about the first of a kind, only where the rest doesn't settle it
      let first ← firstFacts
      if first.isEmpty then pure none else omegaProveIn p first
  let some h := h? | return none
  unless ← withSummaries.get do return some h
  let h ← instantiateMVars h; let ty ← instantiateMVars p
  if h.approxDepth < 12 || h.hasMVar || ty.hasMVar then return some h
  return some (← mkAuxTheorem ty h (zetaDelta := true))

/-- Projection of the flags of a logical instruction. -/
def flagProj (n : Name) (f : Expr) : Option Expr :=
  match f.getAppFnArgs with
  | (``logicFlags, #[w, r]) =>
    match n with
    | `n => some (mkApp2 (mkConst ``BitVec.msb) w r)
    | `z =>
      let ty := mkApp (mkConst ``BitVec) w
      some (mkApp4 (mkConst ``BEq.beq [0]) ty (mkApp2 (mkConst ``instBEqOfDecidableEq [0]) ty (mkApp (mkConst ``instDecidableEqBitVec) w)) r (mkApp2 (mkConst ``BitVec.ofNat) w (mkNatLit 0)))
    | _ => some (mkConst ``false)
  | _ => none

@[a64_val] theorem beq_ff (b : Bool) : (b == false) = !b := by cases b <;> rfl
@[a64_val] theorem bne_ff (b : Bool) : (b != false) = b := by cases b <;> rfl

/-- The proposition behind a condition, with a proof of `(c.holds f = true) = P`. -/
partial def condProp (c : Cond) (f : Expr) : X (Expr × Expr) := do
  let ce := toExpr c
  let lhs ← mkEq (mkApp2 (mkConst ``Cond.holds) ce f) (mkConst ``true)
  let viaSimp (e : Expr) (pre? : Option Expr) : X (Expr × Expr) := do
    -- pre : holds c f = e
    let e2 ← mkEq e (mkConst ``true)
    let r ← sv e2
    let h2 ← r.getProof
    match pre? with
    | none =>
      let (_, h1) ← absEq (m := MetaM) (valuesOf f f (mkConst ``Unit)) lhs fun sub _ => return (sub e2, ← mkEqRefl (sub e2))
      return (r.expr, ← mkEqTrans h1 h2)
    | some p =>
      let g ← withLocalDeclD `b (mkConst ``Bool) fun x => do mkLambdaFVars #[x] (← mkEq x (mkConst ``true))
      return (r.expr, ← mkExpectedTypeHint (← mkEqTrans (← mkCongrArg g p) h2) (← mkEq lhs r.expr))
  match f.getAppFnArgs with
  | (``Flags.mk, _) =>
    let r ← whnf (mkApp2 (mkConst ``Cond.holds) ce f)
    if r.isConstOf ``true then return (mkConst ``True, ← mkEqTrue (← mkExpectedTypeHint boolRfl lhs))
    if r.isConstOf ``false then return (mkConst ``False, ← mkEqFalse (← mkExpectedTypeHint (mkConst ``Bool.false_ne_true) (mkNot lhs)))
  | (``subFlags, #[w, a, b, _]) =>
    let n? := match c with
      | .eq => some ``cmp_eq | .ne => some ``cmp_ne | .cs => some ``cmp_cs | .cc => some ``cmp_cc | .hi => some ``cmp_hi
      | .ls => some ``cmp_ls | .lt => some ``cmp_lt | .ge => some ``cmp_ge | .le => some ``cmp_le | .gt => some ``cmp_gt
      | _ => none
    if let some n := n? then
      let h := mkApp3 (mkConst n) w a b
      let_expr Eq _ _ rhs := ← inferType h | throwError "condition"
      return ← viaSimp rhs (some h)
  | (``ite, #[_, p, inst, f1, f2]) =>
    let (p1, h1) ← condProp c f1
    let (p2, h2) ← condProp c f2
    -- (if p then f1 else f2) holds = if p then P1 else P2
    let h ← mkAppOptM ``holds_ite_prop #[ce, p, inst, f1, f2, p1, p2, h1, h2]
    let_expr Eq _ _ rhs := ← inferType h | throwError "condition"
    let r ← sv rhs
    return (r.expr, ← mkEqTrans h (← r.getProof))
  | _ => pure ()
  -- by projections
  let pr (n : Name) : Expr := (flagProj n f).getD (mkApp (mkConst (``Flags ++ n)) f)
  let nt (a : Expr) := mkApp (mkConst ``Bool.not) a
  let andE (a b : Expr) := mkApp2 (mkConst ``Bool.and) a b
  let orE (a b : Expr) := mkApp2 (mkConst ``Bool.or) a b
  let e ← match c with
    | .eq => pure (pr `z) | .ne => pure (nt (pr `z)) | .cs => pure (pr `c) | .cc => pure (nt (pr `c))
    | .mi => pure (pr `n) | .pl => pure (nt (pr `n)) | .vs => pure (pr `v) | .vc => pure (nt (pr `v))
    | .hi => pure (andE (pr `c) (nt (pr `z))) | .ls => pure (orE (nt (pr `c)) (pr `z))
    | .al => pure (mkConst ``true)
    | .ge => mkAppM ``BEq.beq #[pr `n, pr `v] | .lt => mkAppM ``bne #[pr `n, pr `v]
    | .gt => andE (nt (pr `z)) <$> mkAppM ``BEq.beq #[pr `n, pr `v] | .le => orE (pr `z) <$> mkAppM ``bne #[pr `n, pr `v]
  let e ← match f.getAppFnArgs with
    | (``subFlags, _) | (``addFlags, _) | (``sbcFlags, _) =>
      let ctx := (← read).sctx
      let ctx := ctx.setSimpTheorems (ctx.simpTheorems.push (← #[``Cond.holds, ``subFlags, ``addFlags, ``sbcFlags].foldlM (fun t n => t.addDeclToUnfold n) ({} : SimpTheorems)))
      let e0 ← mkEq (mkApp2 (mkConst ``Cond.holds) ce f) (mkConst ``true)
      let (r, _) ← simp e0 ctx (← read).procs
      return (r.expr, ← mkExpectedTypeHint (← r.getProof) (← mkEq lhs r.expr))
    | _ => pure e
  viaSimp e none

inductive Decision | yes (h : Expr) | no (h : Expr) | open_

/-- Inverse of an odd number modulo `2 ^ 64`, and so modulo every smaller power. -/
def invPow (m : Nat) : Nat := (List.range 6).foldl (fun x _ => x * (2 ^ 65 + 2 - m * x % 2 ^ 64) % 2 ^ 64) m

/-- Divisibility tests that a compiler wrote as a comparison, see `div_test`. -/
def divTest (e : Expr) : SimpM Simp.Step := do
  let (y, k, form) ← match e.getAppFnArgs with
    | (``LT.lt, #[_, _, a, b]) =>
      match wordLit? a, wordLit? b with
      | some k, none => pure (b, k, 0)
      | none, some k => pure (a, k, 1)
      | _, _ => return .continue
    | (``LE.le, #[_, _, a, b]) =>
      match wordLit? a, wordLit? b with
      | some k, none => pure (b, k, 2)
      | none, some k => pure (a, k, 3)
      | _, _ => return .continue
    | _ => return .continue
  if (form == 1 || form == 2) && k == 0 then return .continue
  let L := if form == 1 || form == 2 then k - 1 else k
  let some w ← widthOf? y | return .continue
  if w != 32 && w != 64 then return .continue
  let (z, r) := if y.isAppOfArity ``BitVec.rotateRight 3 then (y.appFn!.appArg!, y.appArg!.nat?.getD 64) else (y, 0)
  if r ≥ w then return .continue
  let (l, s) := (parseLin z).run {}
  unless s.atoms.size == 1 do return .continue
  let p := polyOf l 1 w
  let m := p[1]!; let c := p[0]!
  if m % 2 == 0 then return .continue
  let d := invPow m % 2 ^ w
  let D := d * 2 ^ r
  if d * m % 2 ^ w != 1 || D < 3 || D > 2 ^ 24 then return .continue
  let x := s.atoms[0]!
  let lit := litW w
  let H := 2 ^ (w - 1)
  let hH := boolRfl
  let hm ← mkExpectedTypeHint (← mkEqRefl (lit 1)) (← mkEq (bMul w (lit d) (lit m)) (lit 1))
  let test ← (do
    if c == 0 && L < 2 ^ (w - r) && D * L < 2 ^ w && 2 ^ w ≤ D * (L + 1) then
      let z' := bMul w (lit m) x
      let h := mkAppN (mkConst ``div_test_u) #[mkNatLit w, lit m, lit d, x, mkNatLit r, mkNatLit L, mkNatLit D, mkNatLit (2 ^ w), hH, boolRfl, hm]
      return some (z', h, ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[x], mkNatLit D]) (mkNatLit 0))
    let a := c / 2 ^ r
    if L < 2 ^ (w - r) && c == 2 ^ r * a && D * a < H + 1 && H < D * (a + 1) && a ≤ L && D * (L - a) < H && H ≤ D * (L - a + 1) then
      let z' := bAdd w (bMul w (lit m) x) (lit c)
      let h := mkAppN (mkConst ``div_test) #[mkNatLit w, lit m, lit c, lit d, x, mkNatLit r, mkNatLit L, mkNatLit a, mkNatLit D, mkNatLit H, hH, boolRfl, hm]
      return some (z', h, ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toInt #[x], toExpr (D : Int)]) (toExpr (0 : Int)))
    return none : MetaM (Option (Expr × Expr × Expr)))
  let some (z', h, q) := test | return .continue
  -- `y = z'.rotateRight r`
  let some hz ← linEq? z z' w | return .continue
  let f ← withLocalDeclD `t (bvTy w) fun t => do mkLambdaFVars #[t] (mkApp3 (mkConst ``BitVec.rotateRight) (mkNatLit w) t (mkNatLit r))
  let y' := mkApp3 (mkConst ``BitVec.rotateRight) (mkNatLit w) z' (mkNatLit r)
  let hy ← mkCongrArg f hz
  let hy ← if y.isAppOfArity ``BitVec.rotateRight 3 then pure (mkExpectedPropHint hy (← mkEq y y'))
    else mkEqTrans (← mkEqSymm (mkApp2 (mkConst ``ror_zero) (mkNatLit w) z)) (mkExpectedPropHint hy (← mkEq (mkApp3 (mkConst ``BitVec.rotateRight) (mkNatLit w) z (mkNatLit r)) y'))
  let kE := lit k
  let g ← withLocalDeclD `t (bvTy w) fun t => do
    mkLambdaFVars #[t] (← match form with
      | 0 => mkAppM ``LT.lt #[kE, t] | 1 => mkAppM ``LT.lt #[t, kE] | 2 => mkAppM ``LE.le #[kE, t] | _ => mkAppM ``LE.le #[t, kE])
  let h1 ← mkCongrArg g hy
  let kN := if form == 1 || form == 2 then mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat) (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) (mkNatLit L) (mkNatLit 1) else mkNatLit L
  let hk ← mkExpectedTypeHint (← mkEqRefl (mkNatLit k)) (← mkEq (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) kE) kN)
  let h := mkExpectedPropHint h (mkIff (leE (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit w) y') (mkNatLit L)) q)
  let n := match form with | 0 => ``gt_nat | 1 => ``lt_nat | 2 => ``ge_nat | _ => ``le_nat
  let h2 := mkAppN (mkConst n) #[mkNatLit w, y', mkNatLit L, kE, q, hk, h]
  let new := if form == 0 || form == 2 then mkNot q else q
  return .visit { expr := new, proof? := some (mkExpectedPropHint (← mkEqTrans h1 h2) (← mkEq e new)) }
simproc_decl divLt ((_ : BitVec _) < _) := divTest
simproc_decl divLe ((_ : BitVec _) ≤ _) := divTest

/-! ### Bounds of loop counters

A loop that ends when `t` reaches a value leaves one fact `t ≠ k` or `k < t` per iteration. They are kept as one lower and one
upper bound on `t.toNat`, so the facts don't grow with the iterations. -/

theorem at_add {w : Nat} {t c v k : BitVec w} (h : v + c = k) : t = v → t + c = k := fun e => e ▸ h
theorem at_add' {w : Nat} {t c v k : BitVec w} (h : k - c = v) : t + c = k → t = v := fun e => by
  rw [← h, ← e, BitVec.add_sub_cancel]
theorem at_id {w : Nat} {t k : BitVec w} : t = k → t = k := id
theorem lo_bump {w lo : Nat} {t v : BitVec w} {p : Prop} (hlo : lo ≤ t.toNat) (h : ¬ p) (he : t = v → p) (hv : Nat.beq v.toNat lo = true) : lo + 1 ≤ t.toNat := by
  rcases Nat.lt_or_eq_of_le hlo with h1 | h1
  · exact h1
  · exact absurd (he (BitVec.eq_of_toNat_eq (h1.symm.trans (Nat.eq_of_beq_eq_true hv).symm))) h
theorem hi_bump {w hi : Nat} {t v : BitVec w} {p : Prop} (hhi : t.toNat ≤ hi + 1) (h : ¬ p) (he : t = v → p) (hv : Nat.beq v.toNat (hi + 1) = true) : t.toNat ≤ hi := by
  rcases Nat.lt_or_eq_of_le hhi with h1 | h1
  · exact Nat.le_of_lt_succ h1
  · exact absurd (he (BitVec.eq_of_toNat_eq (h1.trans (Nat.eq_of_beq_eq_true hv).symm))) h
theorem below_no {w lo : Nat} {t v : BitVec w} {p : Prop} (hlo : lo ≤ t.toNat) (he : p → t = v) (hv : Nat.blt v.toNat lo = true) : p = False :=
  eq_false fun h => by rw [he h] at hlo; simp at hv; omega
theorem above_no {w hi : Nat} {t v : BitVec w} {p : Prop} (hhi : t.toNat ≤ hi) (he : p → t = v) (hv : Nat.blt hi v.toNat = true) : p = False :=
  eq_false fun h => by rw [he h] at hhi; simp at hv; omega

theorem eq_of_bounds {w n : Nat} {t : BitVec w} (h1 : n ≤ t.toNat) (h2 : t.toNat ≤ n) : t = BitVec.ofNat w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := t.isLt; omega)]; omega

/-- What a condition says about a word: a value, or a bound on its number. The proofs are about the condition without `¬`. -/
inductive Cmp where
  /-- `p ↔ t = v` with both directions -/
  | eq (t v : Expr) (n : Nat) (to from_ : Expr)
  /-- `n ≤ t.toNat` -/
  | lo (t : Expr) (n : Nat) (h : Expr)
  | hi (t : Expr) (n : Nat) (h : Expr)

/-- Read a condition or its negation, with a proof `h` of it if there is one. -/
def readCmp (P : Expr) (h : Expr) : MetaM (Option Cmp) := do
  let num (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> wordLit? e
  let (neg, p) := match P.not? with | some p => (true, p) | none => (false, P)
  -- `a < b` or `a ≤ b` as a bound; `x` is a word or `x.toNat`
  let word (x : Expr) : MetaM (Option Expr) := do
    if x.isAppOfArity ``BitVec.toNat 2 then return some x.appArg!
    if (← widthOf? x).isSome then return some x else return none
  let toN (x : Expr) : MetaM Expr := do return mkApp2 (mkConst ``BitVec.toNat) (mkNatLit (← widthOf? x).get!) x
  let lower (t : Expr) (n : Nat) (h : Expr) : MetaM (Option Cmp) := do
    return some (.lo t n (mkExpectedPropHint h (leE (mkNatLit n) (← toN t))))
  let upper (t : Expr) (n : Nat) (h : Expr) : MetaM (Option Cmp) := do
    return some (.hi t n (mkExpectedPropHint h (leE (← toN t) (mkNatLit n))))
  match p.getAppFnArgs with
  | (``Eq, #[α, a, b]) =>
    let some w := tyWidth? α | return none
    let some k := wordLit? b | return none
    if (wordLit? a).isSome then return none
    if let (``HAdd.hAdd, #[_, _, _, _, t, c]) := a.getAppFnArgs then
      if let some cn := wordLit? c then
        let n := (k + 2 ^ w - cn) % 2 ^ w
        let v := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit n)
        let eq1 ← mkExpectedTypeHint (← mkEqRefl b) (← mkEq (← mkAppM ``HAdd.hAdd #[v, c]) b)
        let eq2 ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (← mkAppM ``HSub.hSub #[b, c]) v)
        return some (.eq t v n (mkAppN (mkConst ``at_add) #[mkNatLit w, t, c, v, b, eq1]) (mkAppN (mkConst ``at_add') #[mkNatLit w, t, c, v, b, eq2]))
    let i := mkAppN (mkConst ``at_id) #[mkNatLit w, a, b]
    return some (.eq a b k i i)
  | (``LT.lt, #[_, _, a, b]) =>
    match num a, num b with
    | some k, none =>
      let some t ← word b | return none
      if neg then upper t k (← mkAppM ``Nat.le_of_not_lt #[mkExpectedPropHint h (mkNot (← mkAppM ``LT.lt #[mkNatLit k, ← toN t]))])
      else lower t (k + 1) h
    | none, some k =>
      let some t ← word a | return none
      if neg then lower t k (← mkAppM ``Nat.le_of_not_lt #[mkExpectedPropHint h (mkNot (← mkAppM ``LT.lt #[← toN t, mkNatLit k]))])
      else if k == 0 then return none
      else upper t (k - 1) (← mkAppM ``Nat.le_of_lt_succ #[mkExpectedPropHint h (← mkAppM ``LT.lt #[← toN t, mkApp (mkConst ``Nat.succ) (mkNatLit (k - 1))])])
    | _, _ => return none
  | (``LE.le, #[_, _, a, b]) =>
    match num a, num b with
    | some k, none =>
      let some t ← word b | return none
      if neg then
        if k == 0 then return none
        upper t (k - 1) (← mkAppM ``Nat.le_of_lt_succ #[mkExpectedPropHint (← mkAppM ``Nat.lt_of_not_le #[mkExpectedPropHint h (mkNot (leE (mkNatLit k) (← toN t)))])
          (← mkAppM ``LT.lt #[← toN t, mkApp (mkConst ``Nat.succ) (mkNatLit (k - 1))])])
      else lower t k h
    | none, some k =>
      let some t ← word a | return none
      if neg then lower t (k + 1) (← mkAppM ``Nat.lt_of_not_le #[mkExpectedPropHint h (mkNot (leE (← toN t) (mkNatLit k)))])
      else upper t k h
    | _, _ => return none
  | _ => return none

/-- The bounds on `t.toNat` that facts of this form state, best first, with the fact. -/
def boundsOf (t : Expr) : MetaM (Option (Nat × FVarId) × Option (Nat × FVarId)) := do
  let mut lo := none; let mut hi := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := d.type
    unless ty.isAppOfArity ``LE.le 4 do continue
    let a := ty.appFn!.appArg!; let b := ty.appArg!
    let is (x : Expr) : Bool := x.isAppOfArity ``BitVec.toNat 2 && x.appArg! == t
    if is b then
      if let some n := a.nat? then if (lo.map (·.1)).getD 0 < n || lo.isNone then lo := some (n, d.fvarId)
    if is a then
      if let some n := b.nat? then if n < (hi.map (·.1)).getD (n + 1) then hi := some (n, d.fvarId)
  return (lo, hi)

/-- Put a new fact into the bounds. The fact goes, and so does the bound that it improves. -/
def compact (g : MVarId) (h : FVarId) : MetaM (Option MVarId) := g.withContext do
  let P ← instantiateMVars (← h.getType)
  let some c ← readCmp P (mkFVar h) | return none
  let put (new : Expr) (old : Option FVarId) : MetaM (Option MVarId) := do
    let (_, g) ← (← g.assert `hbnd (← inferType new) new).intro1P
    let g ← try g.clear h catch _ => pure g
    let g ← match old with | some o => (try g.clear o catch _ => pure g) | none => pure g
    return some g
  let same : MetaM (Option MVarId) := do return some (← try g.clear h catch _ => pure g)
  let num (n : Nat) (t : Expr) (up : Bool) (p : Expr) : MetaM Expr := do
    let x ← mkAppM ``BitVec.toNat #[t]
    return mkExpectedPropHint p (if up then leE x (mkNatLit n) else leE (mkNatLit n) x)
  match c with
  | .eq t v n to _ =>
    unless P.not?.isSome do return none
    let (lo, hi) ← boundsOf t
    let w := v.appFn!.appArg!
    if (lo.map (·.1)).getD 0 == n then
      let tn ← mkAppM ``BitVec.toNat #[t]
      let hlo := match lo with | some (_, f) => mkFVar f | none => mkApp (mkConst ``Nat.zero_le) tn
      put (← num (n + 1) t false (mkAppN (mkConst ``lo_bump) #[w, mkNatLit n, t, v, P.not?.get!, hlo, mkFVar h, to, boolRfl])) (lo.map (·.2))
    else if let some (m, f) := hi then
      if m == n && n > 0 then
        put (← num (n - 1) t true (mkAppN (mkConst ``hi_bump) #[w, mkNatLit (n - 1), t, v, P.not?.get!, mkFVar f, mkFVar h, to, boolRfl])) (some f)
      else return none
    else return none
  | .lo t n p =>
    if t.isAppOf ``List.getD then return none
    match (← boundsOf t).1 with
    | some (m, f) => if f == h then return none else if n ≤ m then same else put p (some f)
    | none => put p none
  | .hi t n p =>
    if t.isAppOf ``List.getD then return none
    match (← boundsOf t).2 with
    | some (m, f) => if f == h then return none else if m ≤ n then same else put p (some f)
    | none => put p none

/-- A condition on a word with known bounds. The next value of a loop counter is open without a proof attempt. -/
def decideBounds (P : Expr) : MetaM (Option Decision) := do
  let x ← mkFreshExprMVar P  -- stands for the proof
  let some c ← readCmp P x | return none
  let neg := P.not?.isSome
  match c with
  | .eq t v n _ from_ =>
    let (lo, hi) ← boundsOf t
    let w := v.appFn!.appArg!
    let p := P.not?.getD P
    let no : MetaM (Option Expr) := do
      if let some (m, f) := lo then if n < m then return some (mkAppN (mkConst ``below_no) #[w, mkNatLit m, t, v, p, mkFVar f, from_, boolRfl])
      if let some (m, f) := hi then if m < n then return some (mkAppN (mkConst ``above_no) #[w, mkNatLit m, t, v, p, mkFVar f, from_, boolRfl])
      return none
    if let some h ← no then
      if neg then return some (.yes (← mkEqTrue (← mkAppM ``of_eq_false #[h]))) else return some (.no h)
    if let some (m, _) := lo then if m ≥ 2 && m == n then
      if let some (m', _) := hi then if n < m' then if ← alone t then return some .open_
    return none
  | .lo t n _ | .hi t n _ =>
    let up := c matches .hi ..
    let (lo, hi) ← boundsOf t
    let isTrue ← (if up then pure (match hi with | some (m, f) => if m ≤ n then some f else none | _ => none)
      else pure (match lo with | some (m, f) => if n ≤ m then some f else none | _ => none))
    let isFalse := if up then (match lo with | some (m, f) => if n < m then some f else none | _ => none)
      else (match hi with | some (m, f) => if m < n then some f else none | _ => none)
    if isTrue.isSome || isFalse.isSome then
      let f := (isTrue <|> isFalse).get!
      let goal := if isTrue.isSome then P else mkNot P
      let some h ← boundProof goal t f | return none
      if isTrue.isSome then return some (.yes (← mkEqTrue h)) else return some (.no (← mkEqFalse h))
    -- `t ≤ m` for the lower bound `m` of a counter
    if let (some (m, _), some (m', _)) := (lo, hi) then
      if m ≥ 2 && m < m' && (if up then n == m || n == m + 1 else n == m + 1 || n == m + 2) && n < m' then if ← alone t then return some .open_
    return none
where
  /-- No other word with bounds depends on the inputs in `t`: such a word may count along with `t`. -/
  alone (t : Expr) : MetaM Bool := do
    let vs := (collectFVars {} t).fvarSet
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isAppOfArity ``LE.le 4 then continue
      let ty ← instantiateMVars d.type
      let a := ty.appFn!.appArg!; let b := ty.appArg!
      let x := if a.nat?.isSome then b else a
      unless (a.nat?.isSome || b.nat?.isSome) && x.isAppOfArity ``BitVec.toNat 2 do continue
      if x.appArg! != t && (collectFVars {} x).fvarIds.any vs.contains then return false
    return true
  boundProof (goal _t : Expr) (f : FVarId) : MetaM (Option Expr) := do
    let m ← mkFreshExprMVar (← mkArrow (← f.getType) goal)
    try
      let known := (← getLCtx).getFVarIds
      let (_, g) ← m.mvarId!.intro1
      let g? ← g.withContext g.falseOrByContra
      if let some g := g? then
        let new ← g.withContext do return (← getLCtx).foldl (init := []) fun l d' => if known.contains d'.fvarId then l else d'.toExpr :: l
        g.withContext do Omega.omega new g {}
      return some (mkApp (← instantiateMVars m) (mkFVar f))
    catch _ => return none

/-- Bounds `x < 2 ^ k` that the facts state directly. -/
def smallBounds : MetaM (Std.HashMap Expr Nat) := do
  let mut small : Std.HashMap Expr Nat := {}
  let num (e : Expr) : Option Nat := e.nat? <|> e.rawNatLit? <|> wordLit? e
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    let bound? : Option (Expr × Nat) := match t.getAppFnArgs with
      | (``LT.lt, #[_, _, a, b]) => (num b).map (a, · - 1)
      | (``LE.le, #[_, _, a, b]) => (num b).map (a, ·)
      | (``Eq, #[_, a, b]) => if a.isAppOfArity ``HShiftRight.hShiftRight 6 then (num b).map (a, ·) else none
      | _ => none
    if let some (a, n) := bound? then
      let x := if a.isAppOfArity ``BitVec.toNat 2 then a.appArg! else a
      -- a bound on a word shifted right bounds the word
      let (x, n) := match x.getAppFnArgs with
        | (``HShiftRight.hShiftRight, #[_, cTy, _, _, y, c]) =>
          match (if cTy.isConstOf ``Nat then c.nat? <|> c.rawNatLit? else none) with
          | some cn => if cn < 64 then (y, (n + 1) * 2 ^ cn - 1) else (x, n)
          | none => (x, n)
        | _ => (x, n)
      let k := if n == 0 then 1 else n.log2 + 1
      small := small.insert x (min k (small.getD x 1000))
  return small

/-- The proof of a bound that a fact states. -/
def boundOf (small : Std.HashMap Expr Nat) (e : Expr) : MetaM (Option (Nat × Expr)) := do
  let some k := small[e.appArg!]? | return none
  let lt ← mkAppM ``LT.lt #[e, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (d.type.find? (· == e.appArg!)).isSome do continue
    -- a fact about the word shifted right, as a fact about the number
    if (d.type.find? fun s => s.isAppOfArity ``HShiftRight.hShiftRight 6).isSome then
      let r ← (try
        match ← wordFact d.toExpr with
        | some (y, _, _, f) =>
          if y == e.appArg! then
            match ← omegaFacts #[f] (← mkAppM ``LT.lt #[e, mkNatLit (2 ^ k)]) with
            | some h => pure (some (k, ← mkExpectedTypeHint h lt))
            | none => pure none
          else pure none
        | none => pure none
      catch _ => pure none : MetaM (Option (Nat × Expr)))
      if r.isSome then return r
      continue
    unless d.type.isAppOf ``LT.lt || d.type.isAppOf ``LE.le do continue
    let n ← mkFreshExprMVar (← mkArrow d.type (← mkAppM ``LT.lt #[e, mkNatLit (2 ^ k)]))
    let ok ← (try
      let known := (← getLCtx).getFVarIds
      let (_, g) ← n.mvarId!.intro1
      let g? ← g.withContext g.falseOrByContra
      if let some g := g? then
        let new ← g.withContext do return (← getLCtx).foldl (init := []) fun l d' => if known.contains d'.fvarId then l else d'.toExpr :: l
        g.withContext do Omega.omega new g {}
      return true
    catch _ => return false : MetaM Bool)
    if ok then return some (k, ← mkExpectedTypeHint (mkApp (← instantiateMVars n) d.toExpr) lt)
  return none

/-- `decideP` by the truth table, for a condition on few input bits. `open_` if all facts about these inputs were used. -/
def decideTT (P : Expr) : MetaM (Option (Decision × Option UInt64)) := do
  let mut vs := (collectFVars {} P).fvarSet
  if vs.isEmpty then return none
  let small ← smallBounds
  let width (v : FVarId) : MetaM Nat := do
    let ty ← whnfR (← v.getType)
    let some w := tyWidth? ty | return 1000
    return min w (small.getD (mkFVar v) 1000)
  let mut bits := 0
  for v in vs do bits := bits + (← width v)
  if bits > 14 then return none
  -- inputs that facts link to these, while they are few
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let ws := (collectFVars {} (← instantiateMVars d.type)).fvarIds
    unless ws.any vs.contains do continue
    let new := ws.filter (!vs.contains ·)
    let mut b := 0
    for v in new do b := b + (← width v)
    if bits + b ≤ 12 then
      bits := bits + b
      for v in new do vs := vs.insert v
  let mut hyps := #[]
  let mut all := true
  let mut rest : UInt64 := 7
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let ws := (collectFVars {} (← instantiateMVars d.type)).fvarIds
    if ws.isEmpty then continue
    if ws.all vs.contains then hyps := hyps.push d.toExpr
    else if ws.any vs.contains then all := false; rest := mixHash rest (hash d.type)
  let narrow := boundOf small
  if let some h ← truthProve (mkNot P) hyps narrow 14 true then return some (.no (← mkEqFalse h), none)
  if let some h ← truthProve P hyps narrow 14 true then return some (.yes (← mkEqTrue h), none)
  return some (.open_, if all then none else some (vs.toList.foldl (fun h v => mixHash h (hash v)) rest))

/-- Is `P` settled by the context? The proof is of `P = True` or `P = False`. -/
def decideP (P : Expr) : Y Decision := do
  if P.isConstOf ``True then return .yes (← mkEqRefl P)
  if P.isConstOf ``False then return .no (← mkEqRefl P)
  let np := mkNot P
  -- a fact of the context
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if d.type == P then return .yes (← mkEqTrue d.toExpr)
    if d.type == np then return .no (← mkEqFalse d.toExpr)
  if let some r ← decideBounds P then
    -- the guess that a loop goes on is only for the loop itself
    unless r matches .open_ && !(← getThe ES).loops do return r
  if (← getThe ES).loops then
    if let some c ← readCmp P (← mkFreshExprMVar P) then
      let t := match c with | .eq t .. | .lo t .. | .hi t .. => t
      let (lo, hi) ← boundsOf t
      if lo.isNone || hi.isNone then
        let n := (← getThe ES).asked.getD t 0
        modifyThe ES fun s => { s with asked := s.asked.insert t (n + 1) }
        if n ≥ 2 then
          modifyThe ES fun s => { s with asked := s.asked.erase t, want := some (.bounds t) }
          throwError "bounds of {t}"
  let mut key : Option UInt64 := none
  if let some (r, k) ← decideTT P then
    let some k := k | return r
    if (← getThe ES).dull.getD k 0 ≥ 3 then return r
    key := some k
  if let some h ← omegaProve np then return .no (← mkEqFalse h)
  if let some h ← omegaProve P then return .yes (← mkEqTrue h)
  if let some k := key then modifyThe ES fun s => { s with dull := s.dull.insert k (s.dull.getD k 0 + 1) }
  return .open_

def evalPc (e : Expr) : Expr :=
  if (wordLit? e).isSome then e else
  let (l, s) := (parseLin e).run {}
  if s.atoms.isEmpty then wordLit ((polyOf l 0)[0]!) else e

partial def noMData (e : Expr) : Expr := e.replace fun
  | .mdata _ b => some (noMData b)
  | _ => none

/-- `n` applied to arguments given by name, without a type check. -/
def mkNamed (n : Name) (named : List (Name × Expr)) : MetaM Expr := do
  let c := mkConst n
  let mut ty := (← getConstInfo n).type
  let mut e := c
  repeat
    match ty with
    | .mdata _ t => ty := t
    | .forallE nm _ b _ =>
      let some v := named.lookup nm | throwError "{n}: no value for {nm}"
      e := mkApp e v; ty := b
    | _ => break
  return e

/-- Evaluate with the values as variables; proof of `raw = new`, none if nothing changed. -/
def evAbs (vals : Array Expr) (raw : Expr) (evf : Expr → X Expr) : X (Expr × Option Expr) := do
  let (new, h) ← absEq (m := X) vals raw fun _ raw' => do
    let new' ← evf raw'
    return (new', ← mkEqRefl new')
  if new == raw then return (raw, none) else return (new, some h)

def changed (C : Expr) : Option Nat :=
  if C.isAppOfArity ``List.set 4 then natLit? C.appFn!.appArg! else none

partial def listElems (e : Expr) : Array Expr := Id.run do
  let mut e := e; let mut r := #[]
  while e.isAppOfArity ``List.cons 3 do
    r := r.push e.appFn!.appArg!; e := e.appArg!
  return r

/-- Proof of a raw `WP` from a new goal in normal form. -/
def next (w0 : WPv) (ty : Expr) : Y Expr := do
  let some w := wp? ty | throwError "WP expected, got {ty}"
  let vals := valuesOf w0.r w0.f w0.C
  let (r1, hr1) ← evAbs vals w.r evRegs
  let (f1, hf1) ← evAbs vals w.f evFlags
  let k? := changed w.C
  -- the contents before this step stay closed: only the new stores are evaluated
  let (C1, hC1) ← evAbs (listElems w0.C ++ vals) w.C evC
  let (r', pr) ← normRegs r1
  let (f', pf) ← normFlags f1
  let (C', pC) ← normC C1 k?
  let w' := { w with r := r', f := f', C := C', pc := evalPc w.pc }
  let m ← mkFreshExprSyntheticOpaqueMVar w'.expr
  modify (·.push m.mvarId!)
  let g (raw e1 new : Expr) (h1 p : Option Expr) : MetaM Expr := do
    match h1, p with
    | none, none => mkEqRefl new
    | some h, none => return h
    | none, some p => return p
    | some h, some p => return mkApp6 (mkConst ``Eq.trans [1]) (← inferType raw) raw e1 new h p
  mkNamed ``WP.cast [(`E, w.E), (`G, w.G), (`r, w.r), (`pc, w'.pc), (`f, w.f), (`C, w.C), (`Q, w.Q), (`r', r'), (`f', f'), (`C', C'),
    (`hr, ← g w.r r1 r' hr1 pr), (`hf, ← g w.f f1 f' hf1 pf), (`hC, ← g w.C C1 C' hC1 pC), (`h, m)]

/-- Instantiate a rule by argument names. Arguments that are left and are `WP` goals become new goals. -/
def rule (n : Name) (w : WPv) (named : List (Name × Expr)) : Y Expr := do
  let c := mkConst n
  let (ms, bis, _) ← forallMetaTelescope (noMData (← inferType c))
  let img := (← read).imgE
  let common : List (Name × Expr) := [(`E, w.E), (`img, img), (`G, w.G), (`r, w.r), (`pc, w.pc), (`f, w.f), (`C, w.C), (`Q, w.Q)]
  for m in ms do
    let nm := (← m.mvarId!.getDecl).userName
    if let some v := (named.lookup nm) <|> (common.lookup nm) then m.mvarId!.assign v
  for (m, bi) in ms.zip bis do
    if ← m.mvarId!.isAssigned then continue
    let ty ← instantiateMVars (← m.mvarId!.getType)
    if bi.isInstImplicit then m.mvarId!.assign (← synthInstance ty); continue
    if (wp? ty).isSome then m.mvarId!.assign (← next w ty)
    else throwError "rule {n}: argument {(← m.mvarId!.getDecl).userName} : {ty}"
  instantiateMVars (mkAppN c ms)

/-- Evaluate and simplify; proof of `raw = result`. -/
def evS (w : WPv) (raw : Expr) : Y (Expr × Expr) := do
  let (e, h?) ← evAbs (valuesOf w.r w.f w.C) raw ev
  let r ← sv e
  let some h := h? | return (r.expr, ← r.getProof)
  match r.proof? with
  | none => return (r.expr, h)
  | some p => return (r.expr, mkApp6 (mkConst ``Eq.trans [1]) (← inferType raw) raw e r.expr h p)

partial def findOk (E : Expr) : MetaM Expr := do
  if E.isAppOfArity ``Env.mon 2 then return ← mkAppM ``Env.Ok.mon #[← findOk E.appFn!.appArg!, E.appArg!]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    match d.type.getAppFnArgs with
    | (``Env.Ok, #[E', _, _]) => if E' == E then return d.toExpr
    | _ => pure ()
  throwError "no Env.Ok"

structure SegAt where
  k : Nat
  g : Expr
  base : Expr
  size : Expr
  c : Expr
  off : Expr
  offN : Option Nat
  hea : Expr

/-- Resolve an address: literal, or segment and offset. `raw` is the address as the rule states it. -/
def resolve (w : WPv) (raw : Expr) : Y (Sum Expr SegAt × Expr) := do
  let (A, pA) ← evS w raw
  let gs := listElems w.G
  let cs := listElems w.C
  let mk (k : Nat) (off : Expr) (h : Expr) : MetaM SegAt := do
    let g := gs[k]!
    let #[_, _, b, n] := g.getAppArgs | throwError "segment"
    let at' := mkApp2 (mkConst ``Seg.at) g off
    let h ← mkExpectedTypeHint h (← mkEq A at')
    let hea ← mkEqTrans pA h
    return { k, g, base := b, size := n, c := cs[k]!, off, offN := natLit? off, hea }
  if let some a := wordLit? A then
    for k in [0:gs.size] do
      let #[_, _, b, n] := gs[k]!.getAppArgs | throwError "segment"
      if let some b := wordLit? b then
        if b ≤ a && (match natLit? n with | some n => a < b + n | none => false) then
          return (.inr (← mk k (mkNatLit (a - b)) (← mkEqRefl A)), pA)
    return (.inl A, pA)
  let (l, s) := (parseLin A).run {}
  let p := polyOf l s.atoms.size
  for k in [0:gs.size] do
    let #[_, _, b, n] := gs[k]!.getAppArgs | throwError "segment"
    if let some i := s.atoms.findIdx? (· == b) then
      if p[i + 1]! == 1 then
        let p' := p.set! (i + 1) 0
        let rest := buildLin s.atoms p'
        if let some c := wordLit? rest then
          let some h ← linEq? A (wAdd b rest) | throwError "address"
          return (.inr (← mk k (mkNatLit c) h), pA)
        else
          let some h ← linEq? A (wAdd b rest) | throwError "address"
          let h ← mkEqTrans h (mkApp3 (mkConst ``seg_sym) b rest n)
          return (.inr (← mk k (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) rest) h), pA)
  -- literal base with a symbolic index
  for k in [0:gs.size] do
    let #[_, _, b, n] := gs[k]!.getAppArgs | throwError "segment"
    if let (some bn, some nn) := (wordLit? b, natLit? n) then
      if bn ≤ p[0]! && p[0]! < bn + nn then
        let rest := buildLin s.atoms (p.set! 0 (p[0]! - bn))
        let some h ← linEq? A (wAdd b rest) | throwError "address"
        let h ← mkEqTrans h (mkApp3 (mkConst ``seg_sym) b rest n)
        return (.inr (← mk k (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) rest) h), pA)
  if let some p := findIte A then want (.cond p) m!"address {A}"
  return (.inl A, pA)

theorem le_of_len (x b n : Nat) (h : b = n) (h' : Nat.ble x n = true) : x ≤ b := h ▸ Nat.le_of_ble_eq_true h'
theorem le_of_low (x b n : Nat) (h : n ≤ b) (h' : Nat.ble x n = true) : x ≤ b := Nat.le_trans (Nat.le_of_ble_eq_true h') h
def leProof (a b : Expr) : Y Expr := do
  let p ← mkAppM ``LE.le #[a, b]
  match (← (evalNat a).run), (← (evalNat b).run) with
  | some x, some y =>
    if x ≤ y then return ← mkExpectedTypeHint (← mkAppOptM ``Nat.le_of_ble_eq_true #[a, b, boolRfl]) p
    else throwError "access outside the segment: {p}"
  | x?, _ =>
    -- a length that a fact states
    let same (t : Expr) : Bool := t == b || (t.isAppOfArity ``List.length 2 && b.isAppOfArity ``List.length 2 && t.appArg! == b.appArg!)
    if let some x := x? then
      for d in ← getLCtx do
        if d.isImplementationDetail then continue
        match (← instantiateMVars d.type).cleanupAnnotations.getAppFnArgs with
        | (``Eq, #[_, t, n]) =>
          if same t then if let some n' := natLit? n then if x ≤ n' then
            return ← mkExpectedTypeHint (mkAppN (mkConst ``le_of_len) #[mkNatLit x, b, mkNatLit n', d.toExpr, boolRfl]) p
        | (``LE.le, #[_, _, n, t]) =>
          if same t then if let some n' := natLit? n then if x ≤ n' then
            return ← mkExpectedTypeHint (mkAppN (mkConst ``le_of_low) #[mkNatLit x, b, mkNatLit n', d.toExpr, boolRfl]) p
        | _ => pure ()
    if let some h ← omegaProve p then return h
    if (← getThe ES).probing then return ← mkFreshExprSyntheticOpaqueMVar p
    want (.vars (← smallVars a)) m!"bound not proved: {p}"

def nAdd (a : Expr) (n : Nat) : Expr :=
  match natLit? a with
  | some k => mkNatLit (k + n)
  | none => mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
      (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a (mkNatLit n)

/-- Whether a loop has filled a part of these contents. -/
partial def hasFill (m : Expr) : Bool :=
  match m.getAppFnArgs with
  | (``Mm.wr, #[_, _, _, m']) => hasFill m'
  | (``Mm.base, #[f]) => f.isAppOfArity ``fill 4 || f.isAppOfArity ``recs 5
  | _ => false
/-- Whether a loop has filled records in these contents. -/
partial def hasRecs (m : Expr) : Bool :=
  match m.getAppFnArgs with
  | (``Mm.wr, #[_, _, _, m']) => hasRecs m'
  | (``Mm.base, #[f]) => f.isAppOfArity ``recs 5
  | _ => false

def wSub := bSub 64
def wMul := bMul 64

/-- A number that is a literal, the number of a word, or such a number and a literal, as a word. Only a guess: the sum may wrap. -/
def offWord? (e : Expr) : Option Expr :=
  match natLit? e with
  | some n => if n < 2 ^ 64 then some (wordLit n) else none
  | none => match e.getAppFnArgs with
    | (``BitVec.toNat, #[w, x]) => if natLit? w == some 64 then some x else none
    | (``HAdd.hAdd, #[_, _, _, _, a, k]) => do
      let k ← natLit? k
      guard (a.isAppOfArity ``BitVec.toNat 2 && natLit? a.appFn!.appArg! == some 64)
      return wAdd a.appArg! (wordLit k)
    | _ => none

def natMul (k : Nat) (a : Expr) : Expr := mkApp6 (mkConst ``HMul.hMul [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
  (mkApp2 (mkConst ``instHMul [0]) (mkConst ``Nat) (mkConst ``instMulNat)) (mkNatLit k) a
def natAdd (a b : Expr) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) (mkConst ``Nat) (mkConst ``Nat) (mkConst ``Nat)
  (mkApp2 (mkConst ``instHAdd [0]) (mkConst ``Nat) (mkConst ``instAddNat)) a b
def ltE (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) (mkConst ``Nat) (mkConst ``instLTNat) a b
def wordNat (x : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) x

/-- Shifts of a word to the left by a literal as products. -/
def asProducts (e : Expr) : Expr := e.replace fun t =>
  if t.isAppOfArity ``HShiftLeft.hShiftLeft 6 then do
    let k ← natLit? t.appArg!
    let w ← natLit? (← if (t.getArg! 0).isAppOfArity ``BitVec 1 then some (t.getArg! 0).appArg! else none)
    guard (k < 32)
    return bMul w (litW w (2 ^ k)) t.appFn!.appArg!
  else none

/-- Which value of a sequence with `s` bytes each is at `off`, if the first is at `o`. -/
def valueIndex (o off : Expr) (s : Nat) : Option Expr := do
  let a ← offWord? off; let b ← offWord? o
  let (l, st) := (parseLin (wSub a b)).run {}
  let p := polyOf l st.atoms.size
  guard (s > 0 && p.all (· % s == 0))
  return buildLin st.atoms (p.map (· / s))

/-- Elements `l.getD i 0` in a term whose index is not a literal. -/
partial def openElems (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  if !e.hasFVar then acc else
  match e with
  | .app f a =>
    let acc := openElems a (openElems f acc)
    if e.isAppOfArity ``List.getD 4 && !e.hasLooseBVars && (natLit? (e.getArg! 2)).isNone && !acc.contains e then acc.push e else acc
  | .lam _ t b _ | .forallE _ t b _ => openElems b (openElems t acc)
  | .mdata _ b | .proj _ _ b => openElems b acc
  | _ => acc

/-- The code computes the place of a byte in words, a recursive definition of the contract with numbers. In `e` each index that is the same
number as one in the facts about such definitions is written as it stands there. With the proof of `e = e'`. -/
def asContract (e : Expr) : Y (Option (Expr × Expr)) := do
  let defs ← foldedDefs.get
  if defs.isEmpty then return none
  let todo := openElems e
  if todo.isEmpty then return none
  let mut known := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Below || t.isAppOf ``Again then continue
    unless (t.find? fun x => x.isConst && defs.contains x.constName!).isSome do continue
    known := openElems t known
  let mut e := e
  let mut pf? := none
  for x in todo do
    if known.contains x then continue
    let i := x.getArg! 2
    for y in known do
      unless y.getArg! 1 == x.getArg! 1 do continue
      let j := y.getArg! 2
      let some h ← omegaProve (natEq i j) | continue
      let f ← withLocalDeclD `i (mkConst ``Nat) fun v => do
        let x' := mkAppN x.getAppFn (x.getAppArgs.set! 2 v)
        mkLambdaFVars #[v] (e.replace fun t => if t == x then some x' else none)
      let h ← mkCongrArg f h
      let e' := (f.beta #[j])
      let h ← mkExpectedTypeHint h (← mkEq e e')
      pf? := some (← match pf? with | some p => mkEqTrans p h | none => pure h)
      e := e'
      break
  return pf?.map (e, ·)

/-- Value of a load at an offset that is not a literal, or from contents that a loop has filled. -/
partial def symLoad (m sz off : Expr) : Y (Expr × Expr) := do
  let lhs := mkApp3 (mkConst ``Mm.load) sz off m
  match m.getAppFnArgs with
  | (``Mm.wr, #[o, s, v, m']) =>
    let some k := byteAt.szOf s | throwError "size"
    let some n := byteAt.szOf sz | throwError "size"
    let le (a b : Expr) := mkAppM ``LE.le #[a, b]
    let p := mkOr (← le (nAdd o k) off) (← le (nAdd off n) o)
    let skip (h : Expr) : Y (Expr × Expr) := do
      let (x, hx) ← symLoad m' sz off
      let pr ← mkAppOptM ``load_skip #[o, off, s, sz, v, x, m', h, hx]
      return (x, pr)
    if let (some a, some b) := (natLit? o, natLit? off) then
      if a + k ≤ b || b + n ≤ a then return ← skip (← mkDecideProof p)
      if a != b || k != n then
        if let some v ← loadAt sz b m then return (v, ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq lhs v))
    if let some h ← omegaProve p then return ← skip h
    if k == n then
      if let some h ← omegaProve (← mkEq o off) then
        let x := mkApp2 (mkConst ``Size.trunc) sz v
        return (x, ← mkAppOptM ``load_same #[o, off, s, sz, v, m', h, ← mkEqRefl s])
      if n == 1 then
        let (x, hx) ← symLoad m' sz off
        let pr ← mkAppOptM ``load_ite #[o, off, v, x, m', hx]
        let_expr Eq _ _ rhs := ← inferType pr | throwError "load"
        return (rhs, pr)
    if (← getThe ES).probing then return ← skip (← mkFreshExprSyntheticOpaqueMVar p)
    unless (← foldedDefs.get).isEmpty do if let some p := findIte off then want (.cond p) m!"load at one of two places {off}"
    want (.vars (← smallVars off)) m!"load over a store at an unknown distance {off} {o}"
  | (``Mm.base, #[f]) =>
    if isStartData f then startRead.set true
    if let (``fill, #[o, n, g, f0]) := f.getAppFnArgs then return ← filled o n g f0
    if let (``recs, #[o, s, n, F, f0]) := f.getAppFnArgs then return ← recorded o s n F f0
    if let some b := natLit? off then
      if let some v ← loadAt sz b m then return (v, ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq lhs v))
    let v := mkApp3 (mkConst ``rdf) f sz off
    let pr ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq lhs v)
    -- the same for a region that the code reads itself
    unless (← foldedDefs.get).isEmpty || (natLit? off).isSome do
      -- which link is read decides which record is next
      if !(← getThe ES).probing then if let some p := findIte off then want (.cond p) m!"load at one of two places {off}"
      if let .lam _ _ b _ := f then
        if b.isAppOfArity ``List.getD 4 && b.getArg! 2 == .bvar 0 then
          if let some (x, h) ← asContract (f.beta #[off]) then
            let off' := x.getArg! 2
            let h ← mkCongrArg (← withLocalDeclD `o (mkConst ``Nat) fun o => mkLambdaFVars #[o] (mkApp3 (mkConst ``rdf) f sz o)) (← indexProof off off')
            let v' := mkApp3 (mkConst ``rdf) f sz off'
            return (v', ← mkEqTrans pr (← mkExpectedTypeHint h (← mkEq v v')))
    return (v, pr)
  | _ => throwError "memory {m}"
where
  indexProof (i j : Expr) : Y Expr := do
    let some h ← omegaProve (natEq i j) | throwError "index"
    return h
  /-- From `recs o s n F f0`: outside the records, or a field of one of them. -/
  recorded (o sE n F f0 : Expr) : Y (Expr × Expr) := do
    let some k := byteAt.szOf sz | throwError "size"
    let some s := natLit? sE | throwError "stride"
    unless f0.isAppOfArity ``Mm.get 1 do throwError "contents {f0}"
    let m' := f0.appArg!
    let lhs := mkApp3 (mkConst ``Mm.load) sz off m
    let p := mkOr (leE (natAdd o (natMul s n)) off) (leE (nAdd off k) o)
    let skip (h : Expr) : Y (Expr × Expr) := do
      let (x, hx) ← symLoad m' sz off
      return (x, mkAppN (mkConst ``recs_skip) #[o, sE, n, off, F, m', sz, x, h, hx])
    if let some h ← omegaProve p then return ← skip h
    if (← getThe ES).probing then return ← skip (← mkFreshExprSyntheticOpaqueMVar p)
    if let some p := findIte off then want (.cond p) m!"load at one of two places {off}"
    let some (_, flds) := F.listLit? | throwError "fields"
    for (t, j) in flds.zipIdx do
      let #[d, sz', v] := t.getAppArgs | throwError "field"
      unless sz' == sz do continue
      let some i := valueIndex (match natLit? d with | some k => nAdd o k | none => natAdd o d) (asProducts off) s | continue
      let some hn ← omegaProve (leE (nAdd (wordNat i) 1) n) | continue
      let some ho ← omegaProve (natEq off (natAdd (natAdd o (natMul s (wordNat i))) d)) | continue
      let hk := mkExpectedPropHint (← mkEqRefl (← mkAppM ``Option.some #[t])) (← mkEq (← mkAppM ``getElem? #[F, mkNatLit j]) (← mkAppM ``Option.some #[t]))
      let hf := mkExpectedPropHint boolRfl (← mkEq (mkApp3 (mkConst ``fieldAt) F (mkNatLit j) t) (mkConst ``true))
      let hs := mkExpectedPropHint boolRfl (← mkEq (mkApp2 (mkConst ``Nat.ble) (nAdd d k) sE) (mkConst ``true))
      let val := mkApp2 (mkConst ``Size.trunc) sz (mkApp v i).headBeta
      let pr := mkAppN (mkConst ``recs_load) #[o, sE, n, off, mkNatLit j, i, F, f0, t, hk, hf, hs, ho, hn]
      let pr ← mkExpectedTypeHint pr (← mkEq lhs val)
      if let some (val', h) ← asContract val then return (val', ← mkEqTrans pr h)
      return (val, pr)
    want (.vars (← smallVars off)) m!"load from records at an unknown place {off}"
  /-- From `fill o n g f0`: before or after the filled part, one of its values, or a byte on either side. -/
  filled (o n g f0 : Expr) : Y (Expr × Expr) := do
    let some k := byteAt.szOf sz | throwError "size"
    unless f0.isAppOfArity ``Mm.get 1 do throwError "contents {f0}"
    let m' := f0.appArg!
    let p := mkOr (leE (natAdd o n) off) (leE (nAdd off k) o)
    let skip (h : Expr) : Y (Expr × Expr) := do
      let (x, hx) ← symLoad m' sz off
      return (x, mkAppN (mkConst ``fill_skip) #[o, n, off, g, m', sz, x, h, hx])
    if let some h ← omegaProve p then return ← skip h
    if (← getThe ES).probing then return ← skip (← mkFreshExprSyntheticOpaqueMVar p)
    unless g.isAppOfArity ``gen 2 do throwError "a loop reads what it stores"
    let some s := natLit? g.appFn!.appArg! | throwError "stride"
    let v := g.appArg!
    let some i := valueIndex o off s | want (.vars (← smallVars off)) m!"load across the values of a loop {off} {o}"
    let val := mkApp2 (mkConst ``Size.trunc) sz (mkApp v i).headBeta
    if s == k then
      let hi := natEq off (natAdd o (natMul s (wordNat i)))
      if let some h2 ← omegaProve (leE (nAdd (natMul s (wordNat i)) s) n) then
        if let some h1 ← omegaProve hi then
          return (val, mkAppN (mkConst ``fill_load) #[o, n, off, mkNatLit s, i, v, f0, sz, ← mkEqRefl (mkNatLit s), h1, h2])
    if s == 1 && k == 1 then
      let c := mkAnd (leE o off) (ltE off (natAdd o n))
      if let some h ← omegaProve (← mkArrow c (natEq off (natAdd o (wordNat i)))) then
        let (x, hx) ← symLoad m' sz off
        let inst ← synthInstance (mkApp (mkConst ``Decidable) c)
        let pr := mkAppN (mkConst ``fill_ite) #[o, n, off, i, v, m', x, h, hx]
        return (mkApp5 (mkConst ``ite [1]) wordTy c inst val x, pr)
    want (.vars (← smallVars off)) m!"load at the edge of what a loop has stored {off} {o}"

/-- Common arguments of the memory rules. -/
def memArgs (w : WPv) (s : SegAt) (bytes : Nat) : Y (List (Name × Expr)) := do
  let segTy ← inferType s.g
  let hG ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[s.g])) (← mkEq (← mkAppM ``getElem? #[w.G, mkNatLit s.k]) (← mkAppM ``Option.some #[s.g]))
  let hC ← mkExpectedTypeHint (← mkEqRefl (← mkAppM ``Option.some #[s.c])) (← mkEq (← mkAppM ``getElem? #[w.C, mkNatLit s.k]) (← mkAppM ``Option.some #[s.c]))
  let _ := segTy
  let hn ← leProof (nAdd s.off bytes) s.size
  return [(`k, mkNatLit s.k), (`off, s.off), (`g, s.g), (`c, s.c), (`hG, hG), (`hC, hC), (`hea, s.hea), (`hn, hn)]

theorem sp_al {b : Word} {t : Nat} (hb : (b.toNat + t) % 16 = 0) (k : Nat) (h : (Nat.beq (t % 16) 0 && Nat.beq (k % 16) 0) = true) :
    (b + BitVec.ofNat 64 k).toNat % 16 = 0 := by
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
theorem sp_al0 {b : Word} {t : Nat} (hb : (b.toNat + t) % 16 = 0) (h : Nat.beq (t % 16) 0 = true) : b.toNat % 16 = 0 := by
  have := Nat.eq_of_beq_eq_true h; omega
theorem no_sp {a : Addr} {p : Prop} (h : isSp a = false) (h' : isSp a = true) : p := by rw [h] at h'; cases h'

/-- SP is a multiple of 16 where it is the base. -/
def spProof (w : WPv) (a : Addr) : Y Expr := do
  let aE := toExpr a
  let sp := mkApp w.r (toExpr (31 : Reg))
  let claim ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[sp], mkNatLit 16]) (mkNatLit 0)
  let isE := mkApp (mkConst ``isSp) aE
  if !isSp a then
    return mkApp3 (mkConst ``no_sp) aE claim (← mkExpectedTypeHint (rfl' (mkConst ``Bool) (mkConst ``false)) (← mkEq isE (mkConst ``false)))
  let v := w.r.getAppArgs[31]!
  let p ← mkEq (← mkAppM ``HMod.hMod #[← mkAppM ``BitVec.toNat #[v], mkNatLit 16]) (mkNatLit 0)
  let mut h? : Option Expr := none
  if let some d := (← getLCtx).findFromUserName? `hb then
    h? ← observing? (m := MetaM) do
      match v.getAppFnArgs with
      | (``HAdd.hAdd, #[_, _, _, _, b, k]) =>
        let some k := wordLit? k | throwError "sp"
        unless (d.type.find? (· == b)).isSome && k % 16 == 0 do throwError "sp"
        mkExpectedTypeHint (← mkAppM ``sp_al #[d.toExpr, mkNatLit k, boolRfl]) p
      | _ =>
        unless v.isFVar && (d.type.find? (· == v)).isSome do throwError "sp"
        mkExpectedTypeHint (← mkAppM ``sp_al0 #[d.toExpr, boolRfl]) p
  if h?.isNone then h? ← omegaProve p
  let some h := h? | throwError "SP is not shown to be a multiple of 16"
  withLocalDeclD `h (← mkEq isE (mkConst ``true)) fun x => do mkLambdaFVars #[x] (← mkExpectedTypeHint h claim)

/-- The environment without the state of the exclusive monitor. -/
partial def bareEnv (E : Expr) : Expr := if E.isAppOfArity ``Env.mon 2 then bareEnv E.appFn!.appArg! else E
def isStop (e E : Expr) : Bool := e == mkApp (mkConst ``Env.stop) (bareEnv E)

/-- Target of an indirect jump, with the proof. -/
def jump (w : WPv) (rn : Reg) : Y (Expr × Expr) := do
  let (v, he) ← evS w (mkApp2 (mkConst ``gt) w.r (toExpr rn))
  if isStop v w.E then return (v, he)
  if let some p := findIte v then want (.cond p) m!"jump to {v}"
  let some n := wordLit? v | want (.vars (← smallVars v)) m!"indirect jump to {v}"
  return (wordLit n, he)

/-- Split on `P` : both continuations as functions of the new fact. -/
def branch (ty : Expr) (k : Expr → Y Expr) : Y Expr := do
  let .forallE n d b _ := ty | throwError "branch"
  let _ := n
  withLocalDeclD `h d fun x => do
    let k0 := (← getThe (Array MVarId)).size
    let body ← k (b.instantiate1 x)
    let gs ← getThe (Array MVarId)
    for i in [k0:gs.size] do modifyThe ES fun s => { s with fresh := s.fresh.push (gs[i]!, x.fvarId!) }
    mkLambdaFVars #[x] body

/-- As `rule`, for rules with two continuations that take a fact. -/
def ruleB (n : Name) (w : WPv) (named : List (Name × Expr)) (k : Expr → Y Expr) : Y Expr := do
  let c := mkConst n
  let (ms, _, _) ← forallMetaTelescope (noMData (← inferType c))
  let common : List (Name × Expr) := [(`E, w.E), (`img, (← read).imgE), (`G, w.G), (`r, w.r), (`pc, w.pc), (`f, w.f), (`C, w.C), (`Q, w.Q)]
  for m in ms do
    let nm := (← m.mvarId!.getDecl).userName
    if let some v := (named.lookup nm) <|> (common.lookup nm) then m.mvarId!.assign v
  for m in ms do
    if ← m.mvarId!.isAssigned then continue
    m.mvarId!.assign (← branch (← instantiateMVars (← m.mvarId!.getType)) k)
  instantiateMVars (mkAppN c ms)

/-- Value of a load, with the proof. -/
def loadVal (w : WPv) (s : SegAt) (sz : Size) (off : Expr) (offN : Option Nat) : Y (Expr × Expr) := do
  match if hasFill s.c then none else offN with
  | some o =>
    absEq (m := X) (valuesOf w.r w.f w.C) (mkApp3 (mkConst ``Mm.load) (toExpr sz) off s.c) fun sub _ => do
      let some v ← loadAt (toExpr sz) o (sub s.c) | do
        -- a store at an offset that is not known
        let mut c := s.c
        while c.isAppOfArity ``Mm.wr 4 do
          if (natLit? c.getAppArgs[0]!).isNone then want (.vars (← smallVars c.getAppArgs[0]!)) m!"load over a store at {c.getAppArgs[0]!}"
          c := c.appArg!
        throwError "load"
      return (v, ← mkEqRefl v)
  | none => symLoad s.c (toExpr sz) off

/-- The first offset from `k`, a multiple of `bytes`, at which the image has no entry of `bytes` bytes any more; at most `max`. -/
def tableRoom (img : Image) (k bytes : Nat) (max : Nat := 1048576) : Nat := Id.run do
  let mut j := 0
  while j < max && codeHas img (BitVec.ofNat 64 (j + k)) bytes do j := j + bytes
  return j

/-- Run `k` with a proved fact in the context. Its new goals take the fact along, as after a split. -/
def withFact (fact proof : Expr) (k : Y (Option Expr)) : Y (Option Expr) :=
  withLocalDeclD `hbnd fact fun x => do
    let k0 := (← getThe (Array MVarId)).size
    let some body ← k | return none
    let gs ← getThe (Array MVarId)
    for i in [k0:gs.size] do modifyThe ES fun s => { s with fresh := s.fresh.push (gs[i]!, x.fvarId!) }
    return some (mkApp (← mkLambdaFVars #[x] body) proof)

/-- Bounds for the values in `A` that were read from a table of the image at an index that is not known: such a value is at most
the largest entry that its index can reach. The index is bounded as tightly as the facts allow, since entries of other
tables may follow. Returns facts `(rom.read sz (i + k)).toNat ≤ B` with proofs, for the reads that have no bound in the context yet.
With `strided` only the entries count that an index with a stride can reach, as in a table of records where one field is read: then the
reads that have a bound already get a second one if it is tighter. -/
def tableBounds (A : Expr) (strided : Bool := false) : Y (Array (Expr × Expr)) := do
  let img := (← read).image; let imgE := (← read).imgE
  let mut reads : Array Expr := #[]
  let isRead (t : Expr) : Bool := t.isAppOfArity ``Mem.read 3 && t.getAppArgs[0]!.isAppOfArity ``Image.rom 1 && !t.hasLooseBVars
  let mut todo := #[A]
  -- the reads from outside to inside
  while !todo.isEmpty do
    let t := todo.back!; todo := todo.pop
    if isRead t then
      unless reads.contains t do reads := reads.push t
    match t with
    | .app f a => todo := (todo.push f).push a
    | .mdata _ b => todo := todo.push b
    | _ => pure ()
  let mut out := #[]
  for t in reads.reverse do
    let tN := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) t
    -- a bound that is known already
    let mut known := false
    let mut knownB := 2 ^ 64
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      match (← instantiateMVars d.type).getAppFnArgs with
      | (``LE.le, #[_, _, a, _]) | (``LT.lt, #[_, _, a, _]) => if a == tN then known := true
      | _ => pure ()
      if strided then if let (``LE.le, #[_, _, a, b]) := (← instantiateMVars d.type).getAppFnArgs then
        if a == tN then if let some b := b.nat? <|> b.rawNatLit? then knownB := min knownB b
    if known && !strided then continue
    let #[_, szE, addr] := t.getAppArgs | continue
    let some sz := (match szE.constName? with
      | some ``Size.b => some Size.b | some ``Size.h => some Size.h | some ``Size.w => some Size.w | some ``Size.x => some Size.x
      | _ => none) | continue
    let (``HAdd.hAdd, #[_, _, _, _, i, kE]) := addr.getAppFnArgs | continue
    let some k := wordLit? kE | continue
    let iN ← mkAppM ``BitVec.toNat #[i]
    let allLe (cnt : Nat) (le : Expr → MetaM Expr) : Y Expr := do
      let pB ← withLocalDeclD `e (mkConst ``Nat) fun e => do mkLambdaFVars #[e] (← le e)
      let Q ← withLocalDeclD `e (mkConst ``Nat) fun e => do mkLambdaFVars #[e] (← mkEq (← le e) (mkConst ``true))
      uptoParts Q cnt 1024 fun j0 m => do
        let pred ← withLocalDeclD `i (mkConst ``Nat) fun i => do mkLambdaFVars #[i] (← le (← mkAdd (mkRawNatLit j0) i))
        let hc ← auxThm "largest entry" (← mkEq (mkApp2 (mkConst ``allB) (mkRawNatLit m) pred) (mkConst ``true)) boolRfl
        return mkAppN (mkConst ``part_of) #[pB, mkRawNatLit j0, mkRawNatLit m, hc]
    -- first by one lemma for each operation: the kernel checks that at once, but not every proof of the general search (an index that is a
    -- multiple of an entry of another table)
    let upper? ← numberUpper iN
    let lt (n : Nat) : Y (Option Expr) := do
      let ltE ← mkAppM ``LT.lt #[iN, mkNatLit n]
      if let some (u, hu) := upper? then
        if u < n then return some (mkExpectedPropHint (mkAppN (mkConst ``ub_lt) #[iN, mkNatLit u, mkNatLit n, hu, boolRfl]) ltE)
      omegaProve ltE
    let far := tableRoom img k sz.bytes
    -- the least number of bytes that holds every index: first by powers of two, then by halves
    let mut lo := 0; let mut best : Option (Nat × Expr) := none
    for n in ([64, 256, 1024, 4096, 16384, 65536, 262144].filter (· < far)) ++ [far] do
      match ← lt n with
      | some h => best := some (n, h); break
      | none => lo := n
    let some (hi0, h0) := best | continue
    let mut hi := hi0; let mut hp := h0
    let mut fuel := 24
    while hi - lo > sz.bytes && fuel > 0 do
      fuel := fuel - 1
      let mid := (lo + hi) / 2 / sz.bytes * sz.bytes
      if mid ≤ lo then break
      match ← lt mid with
      | some h => hi := mid; hp := h
      | none => lo := mid
    let n := hi
    if strided then
      -- a table of records may hold small values at the one place of a record that the index reaches
      let some (g, r, hr) ← numberStride iN sz.bytes | continue
      if r + sz.bytes > g || r ≥ n then continue
      let cnt := (n - r + g - 1) / g
      let len := g * (cnt - 1) + r + sz.bytes
      let some (TE, hP) ← (try some <$> packedTable imgE kE len catch _ => pure none : MetaM _) | continue
      let B := (List.range cnt).foldl (fun m e => max m (img.rom.read sz (BitVec.ofNat 64 (g * e + r + k))).toNat) 0
      if B + 1 ≥ 2 ^ (8 * sz.bytes) || B ≥ knownB then continue
      let szB := mkApp (mkConst ``Size.bytes) szE
      let hAll ← allLe cnt fun e => do
        return mkApp2 (mkConst ``Nat.ble) (mkApp3 (mkConst ``rdP) TE (← mkAdd (← mkMul (mkRawNatLit g) e) (mkRawNatLit r)) szB) (mkNatLit B)
      let fact ← mkAppM ``LE.le #[tN, mkNatLit B]
      let proof := mkAppN (mkConst ``packed_le_step) #[imgE, kE, mkRawNatLit len, TE, hP, szE, i, mkRawNatLit n, mkRawNatLit g, mkRawNatLit r, mkRawNatLit cnt,
        mkNatLit B, mkExpectedPropHint hp (← mkAppM ``LT.lt #[iN, mkRawNatLit n]), hr, boolRfl, boolRfl, hAll]
      out := out.push (fact, mkExpectedPropHint proof fact)
      continue
    let hs ← if sz.bytes == 1 then mkAppM ``Nat.mod_one #[iN] else do
      let hsE ← mkEq (← mkAppM ``HMod.hMod #[iN, mkNatLit sz.bytes]) (mkNatLit 0)
      if let some h ← numberFact iN hsE then pure h else
      let some h ← omegaProve hsE | continue
      pure h
    let B := (List.range (n / sz.bytes)).foldl (fun m e => max m (img.rom.read sz (BitVec.ofNat 64 (e * sz.bytes + k))).toNat) 0
    -- no news if the largest entry fills the width
    if B + 1 ≥ 2 ^ (8 * sz.bytes) then continue
    -- the entries as one number, read by the kernel a stretch at a time: a read through the image would cost it
    -- thousands of steps, and it keeps the numbers of one check until the check ends
    let some (TE, hP) ← (try some <$> packedTable imgE kE n catch _ => pure none : MetaM _) | continue
    let bytesE := mkApp (mkConst ``Size.bytes) szE
    let cnt := n / sz.bytes
    let le (e : Expr) : MetaM Expr := do
      return mkApp2 (mkConst ``Nat.ble) (mkApp3 (mkConst ``rdP) TE (← mkAppM ``HMul.hMul #[e, bytesE]) bytesE) (mkNatLit B)
    let hAll ← allLe cnt le
    let fact ← mkAppM ``LE.le #[tN, mkNatLit B]
    let hp' ← mkExpectedTypeHint hp (← mkAppM ``LT.lt #[iN, ← mkAppM ``HMul.hMul #[mkRawNatLit cnt, bytesE]])
    let proof := mkAppN (mkConst ``packed_le) #[imgE, kE, mkRawNatLit n, TE, hP, szE, i, mkRawNatLit cnt, mkNatLit B, boolRfl, hp', hs, hAll]
    out := out.push (fact, ← mkExpectedTypeHint proof fact)
  return out

/-- Proof of `EX` for the instruction. -/
def exProof (hE : Expr) (w : WPv) (i : Instr) : Y Expr := do
  let ok := (`hE, hE)
  let ty (p : Expr) (h : Expr) := mkExpectedTypeHint h p
  match i with
  | .nop => rule ``EX.nop w []
  | .adr page rd d => rule ``EX.adr w [(`page, toExpr page), (`rd, toExpr rd), (`d, toExpr d)]
  | .alu op setf sf rd rn o => rule (if setf then ``EX.aluS else ``EX.alu) w [(`op, toExpr op), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`o, toExpr o)]
  | .movi rd v => rule ``EX.movi w [(`rd, toExpr rd), (`v, toExpr v)]
  | .movk sf rd v k => rule ``EX.movk w [(`sf, toExpr sf), (`rd, toExpr rd), (`v, toExpr v), (`k, toExpr k)]
  | .bf k sf rd rn src dst wd =>
    let n ← mkAppM ``ite #[← mkEq (toExpr sf) (mkConst ``true), mkNatLit 64, mkNatLit 32]
    let le (a b : Expr) := mkAppM ``LE.le #[a, b]
    let add (a b : Expr) := mkAppM ``HAdd.hAdd #[a, b]
    let p := mkAnd (← le (mkNatLit 1) (toExpr wd)) (mkAnd (← le (← add (toExpr src) (toExpr wd)) n) (← le (← add (toExpr dst) (toExpr wd)) n))
    let hf ← ty (← mkEq (← mkDecide p) (mkConst ``true)) boolRfl
    rule ``EX.bf w [(`k, toExpr k), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`src, toExpr src), (`dst, toExpr dst), (`w, toExpr wd), (`hf, hf)]
  | .extr sf rd rn rm k =>
    let nm := [(`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`k, toExpr k)]
    if rn == rm && k < (if sf then 64 else 32) then
      let n ← mkAppM ``ite #[← mkEq (toExpr sf) (mkConst ``true), mkNatLit 64, mkNatLit 32]
      let hk ← ty (← mkEq (← mkDecide (← mkAppM ``LT.lt #[toExpr k, n])) (mkConst ``true)) boolRfl
      return ← rule ``EX.ror w (nm ++ [(`hk, hk)])
    rule ``EX.extr w (nm ++ [(`rm, toExpr rm)])
  | .shv t sf rd rn rm => rule ``EX.shv w [(`t, toExpr t), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`rm, toExpr rm)]
  | .div sg sf rd rn rm => rule ``EX.div w [(`sg, toExpr sg), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`rm, toExpr rm)]
  | .un op sf rd rn => rule ``EX.un w [(`op, toExpr op), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn)]
  | .madd sub sf rd rn rm ra => rule ``EX.madd w [(`sub, toExpr sub), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`rm, toExpr rm), (`ra, toExpr ra)]
  | .maddl sg sub rd rn rm ra => rule ``EX.maddl w [(`sg, toExpr sg), (`sub, toExpr sub), (`rd, toExpr rd), (`rn, toExpr rn), (`rm, toExpr rm), (`ra, toExpr ra)]
  | .mulh sg rd rn rm => rule ``EX.mulh w [(`sg, toExpr sg), (`rd, toExpr rd), (`rn, toExpr rn), (`rm, toExpr rm)]
  | .csel k sf rd rn rm c =>
    let nm := [(`k, toExpr k), (`sf, toExpr sf), (`rd, toExpr rd), (`rn, toExpr rn), (`rm, toExpr rm), (`c, toExpr c)]
    value ``EX.cselT ``EX.cselF ``EX.csel nm c
  | .ccmp sub sf rn o f' c =>
    let nm := [(`sub, toExpr sub), (`sf, toExpr sf), (`rn, toExpr rn), (`o, toExpr o), (`f', toExpr f'), (`c, toExpr c)]
    value ``EX.ccmpT ``EX.ccmpF ``EX.ccmp nm c
  | .b d =>
    if d == 0 then throwError "endless loop"
    rule ``EX.b w [(`d, toExpr d)]
  | .bl d => rule ``EX.bl w [(`d, toExpr d)]
  | .br rn => let (t, he) ← jump w rn; rule ``EX.br w [(`rn, toExpr rn), (`t, t), (`he, he)]
  | .ret rn => let (t, he) ← jump w rn; rule ``EX.ret w [(`rn, toExpr rn), (`t, t), (`he, he)]
  | .blr rn => let (t, he) ← jump w rn; rule ``EX.blr w [(`rn, toExpr rn), (`t, t), (`he, he)]
  | .bcond c d =>
    let (P, h) ← condProp c w.f
    cond ``EX.bcondT ``EX.bcondF ``EX.bcondS [(`c, toExpr c), (`d, toExpr d)] P h
  | .cbz nz sf rt d =>
    let raw ← mkEq (mkApp3 (mkConst ``czb) (toExpr nz) (toExpr sf) (mkApp2 (mkConst ``gt) w.r (toExpr rt))) (mkConst ``true)
    let (P, h) ← evS w raw
    cond ``EX.cbzT ``EX.cbzF ``EX.cbzS [(`nz, toExpr nz), (`sf, toExpr sf), (`rt, toExpr rt), (`d, toExpr d)] P h
  | .tbz nz rt k d =>
    let raw ← mkEq (← mkAppM ``BEq.beq #[← mkAppM ``BitVec.getLsbD #[mkApp2 (mkConst ``gt) w.r (toExpr rt), toExpr k], toExpr nz]) (mkConst ``true)
    let (P, h) ← evS w raw
    cond ``EX.tbzT ``EX.tbzF ``EX.tbzS [(`nz, toExpr nz), (`rt, toExpr rt), (`k, toExpr k), (`d, toExpr d)] P h
  | .ldr sz k' rt a =>
    let nm := [ok, (`sz, toExpr sz), (`k', toExpr k'), (`rt, toExpr rt), (`a, toExpr a), (`hsp, ← spProof w a)]
    let (x, pA) ← resolve w (mkApp3 (mkConst ``ael) (toExpr a) w.r w.pc)
    match x with
    | .inl A => codeLoad nm A pA sz
    | .inr s =>
      let args ← memArgs w s sz.bytes
      let (v, hv) ← loadVal w s sz s.off s.offN
      rule ``EX.ldrV w (nm ++ args ++ [(`v, v), (`hv, hv)])
  | .ldp sz k' rt rt2 a =>
    let nm := [ok, (`sz, toExpr sz), (`k', toExpr k'), (`rt, toExpr rt), (`rt2, toExpr rt2), (`a, toExpr a), (`hsp, ← spProof w a)]
    let (x, pA) ← resolve w (mkApp3 (mkConst ``ael) (toExpr a) w.r w.pc)
    match x with
    | .inl A =>
      let some n := wordLit? A | want (.vars (← smallVars A)) m!"LDP from {A}"
      let img := (← read).image; let imgE := (← read).imgE
      let bytesE := mkApp (mkConst ``Size.bytes) (toExpr sz)
      let A2 := wAdd A (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) bytesE)
      let at_ (a : Nat) := wordLit (img.rom.read sz (BitVec.ofNat 64 a)).toNat
      unless codeHas img (BitVec.ofNat 64 n) (2 * sz.bytes) do throwError "load from {A}, outside the segments"
      let has (x : Expr) := do ty (← mkEq (mkApp3 (mkConst ``codeHas) imgE x bytesE) (mkConst ``true)) boolRfl
      let val (x v : Expr) := do ty (← mkEq (mkApp3 (mkConst ``Mem.read) (mkApp (mkConst ``Image.rom) imgE) (toExpr sz) x) v) (← mkEqRefl v)
      let v := at_ n; let u := at_ (n + sz.bytes)
      rule ``EX.ldpCode w (nm ++ [(`x, A), (`hea, pA), (`v, v), (`u, u), (`hk, ← has A), (`hk', ← has A2), (`hv, ← val A v), (`hu, ← val A2 u)])
    | .inr s =>
      let args ← memArgs w s (2 * sz.bytes)
      let (v, hv) ← loadVal w s sz s.off s.offN
      let off2 := nAdd s.off sz.bytes
      let (u, hu) ← loadVal w s sz off2 (s.offN.map (· + sz.bytes))
      let bytesE := mkApp (mkConst ``Size.bytes) (toExpr sz)
      let hn ← ty (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[s.off, ← mkAppM ``HMul.hMul #[mkNatLit 2, bytesE]], s.size]) (args.lookup `hn).get!
      let hu ← ty (← mkEq (mkApp3 (mkConst ``Mm.load) (toExpr sz) (← mkAppM ``HAdd.hAdd #[s.off, bytesE]) s.c) u) hu
      rule ``EX.ldpV w (nm ++ [(`hn, hn)] ++ args ++ [(`v, v), (`hv, hv), (`u, u), (`hu, hu)])
  | .str sz rt a =>
    let nm := [ok, (`sz, toExpr sz), (`rt, toExpr rt), (`a, toExpr a), (`hsp, ← spProof w a)]
    let (x, _) ← resolve w (mkApp3 (mkConst ``ael) (toExpr a) w.r w.pc)
    let .inr s := x | throwError "store outside the segments"
    rule ``EX.str w (nm ++ (← memArgs w s sz.bytes))
  | .stp sz rt rt2 a =>
    let nm := [ok, (`sz, toExpr sz), (`rt, toExpr rt), (`rt2, toExpr rt2), (`a, toExpr a), (`hsp, ← spProof w a)]
    let (x, _) ← resolve w (mkApp3 (mkConst ``ael) (toExpr a) w.r w.pc)
    let .inr s := x | throwError "STP outside the segments"
    let args ← memArgs w s (2 * sz.bytes)
    let bytesE := mkApp (mkConst ``Size.bytes) (toExpr sz)
    let hn ← ty (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[s.off, ← mkAppM ``HMul.hMul #[mkNatLit 2, bytesE]], s.size]) (args.lookup `hn).get!
    rule ``EX.stp w (nm ++ [(`hn, hn)] ++ args)
  | .ldar ex sz rt rn => do
    let (args, s) ← atomicArgs sz rn
    let (v, hv) ← loadVal w s sz s.off s.offN
    rule (if ex then ``EXmon.ldxr else ``EX.ldar) w (args ++ [(`rt, toExpr rt), (`v, v), (`hv, hv)])
  | .stlr sz rt rn => rule ``EX.stlr w ((← atomicArgs sz rn).1 ++ [(`rt, toExpr rt)])
  | .stxr sz rs rt rn => do
    let (args, s) ← atomicArgs sz rn
    let x ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[mkApp2 (mkConst ``Seg.at) s.g s.off, mkApp (mkConst ``Size.bytes) (toExpr sz)]]
    unless w.E.isAppOfArity ``Env.mon 2 && (← isDefEq w.E.appArg! x) do throwError "store-exclusive without its load-exclusive"
    rule ``EXmon.stxr w (args ++ [(`rs, toExpr rs), (`rt, toExpr rt), (`hx, ← mkEqRefl x)])
  | .clrex => rule ``EXmon.clrex w []
  | _ => throwError "no rule for {repr i}"
where
  /-- Segment, offset and alignment of an access whose address must be a multiple of its size. -/
  atomicArgs (sz : Size) (rn : Reg) : Y (List (Name × Expr) × SegAt) := do
    let (x, _) ← resolve w (mkApp w.r (toExpr rn))
    let .inr s := x | throwError "atomic access outside the segments"
    let multiple (x : Expr) : Y Expr := do
      if sz.bytes == 1 then return ← mkAppM ``Nat.mod_one #[x]
      let p ← mkEq (← mkAppM ``HMod.hMod #[x, mkNatLit sz.bytes]) (mkNatLit 0)
      if !p.hasFVar then return ← mkDecideProof p
      let some h ← omegaProve p | want (.vars (← smallVars x)) m!"alignment not proved: {p}"
      return h
    let base ← mkAppM ``BitVec.toNat #[s.base]
    return ([(`hE, hE), (`sz, toExpr sz), (`rn, toExpr rn), (`hsp, ← spProof w (.off rn 0)), (`hal, ← multiple base), (`hal', ← multiple s.off)]
      ++ (← memArgs w s sz.bytes), s)
  cond (nT nF nS : Name) (nm : List (Name × Expr)) (P h : Expr) : Y Expr := do
    match ← decideP P with
    | .yes hp => rule nT w (nm ++ [(`hc, ← mkOfEqTrue (← mkEqTrans h hp))])
    | .no hp => rule nF w (nm ++ [(`hc, ← mkEqTrans h hp)])
    | .open_ =>
      modifyThe ES fun s => { s with paths := s.paths + 1 }
      ruleB nS w (nm ++ [(`P, P), (`hc, h)]) (next w)
  /-- A condition that only selects a value: no split where it is open. -/
  value (nT nF nV : Name) (nm : List (Name × Expr)) (c : Cond) : Y Expr := do
    let (P, h) ← condProp c w.f
    match ← decideP P with
    | .yes hp => rule nT w (nm ++ [(`hc, ← mkOfEqTrue (← mkEqTrans h hp))])
    | .no hp => rule nF w (nm ++ [(`hc, ← mkEqTrans h hp)])
    | .open_ =>
      let inst ← synthInstance (mkApp (mkConst ``Decidable) P)
      rule nV w (nm ++ [(`P, P), (`hc, h), (`dP, inst)])
  tableLoad (nm : List (Name × Expr)) (A pA : Expr) (sz : Size) : Y Expr := do
    let vs ← smallVars A
    let img := (← read).image
    let (``HAdd.hAdd, #[_, _, _, _, i, kE]) := A.getAppFnArgs | want (.vars vs) m!"load from {A}"
    let some k := wordLit? kE | want (.vars vs) m!"load from {A}"
    unless codeHas img (BitVec.ofNat 64 k) sz.bytes do want (.vars vs) m!"load from {A}"
    for v in vs do
      if (← omegaProve (← mkAppM ``LT.lt #[← mkAppM ``BitVec.toNat #[v], mkNatLit 40])).isSome then want (.vars #[v]) m!"table {A}"
    let bytesE := mkApp (mkConst ``Size.bytes) (toExpr sz)
    let iN ← mkAppM ``BitVec.toNat #[i]
    let hs ← if sz.bytes == 1 then mkAppM ``Nat.mod_one #[iN] else do
      let some h ← omegaProve (← mkEq (← mkAppM ``HMod.hMod #[iN, mkNatLit sz.bytes]) (mkNatLit 0)) | throwError "table alignment {A}"
      pure h
    -- the bytes of the image from there on, if they are few
    let some room := (List.range 16385).find? fun j => j == 16384 || j % sz.bytes == 0 && !codeHas img (BitVec.ofNat 64 (j + k)) sz.bytes | throwError "table"
    -- `parts`: with the bounds of the parts of the index and for long tables; `search`: with linear arithmetic for short ones
    let attempt (parts search : Bool) : Y (Option Expr) := do
      -- the bound of the index from the bounds of its parts, by lemmas, if that is enough for some length
      let upper? ← if parts then numberUpper iN else pure none
      for n in ([64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384].filter (· < room)) ++ [room] do
        let ltE ← mkAppM ``LT.lt #[iN, mkNatLit n]
        let some hi ← (do
          if let some (u, hu) := upper? then
            if u < n then return some (mkExpectedPropHint (mkAppN (mkConst ``ub_lt) #[iN, mkNatLit u, mkNatLit n, hu, boolRfl]) ltE)
          if search then omegaProve ltE else return none : Y (Option Expr)) | continue
        let hk ← withLocalDeclD `j (mkConst ``Nat) fun j => do
          let at_ ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) j, kE]
          let c1 ← mkEq (mkApp3 (mkConst ``codeHas) (← read).imgE at_ bytesE) (mkConst ``true)
          let c0 ← mkEq (← mkAppM ``HMod.hMod #[j, bytesE]) (mkNatLit 0)
          mkForallFVars #[j] (← mkArrow (← mkAppM ``LT.lt #[j, mkNatLit n]) (← mkArrow c0 c1))
        -- a table inside one piece of the image: no enumeration of its entries (for 8192 entries that took the kernel 35 s and 4 GB)
        let hk ← if n % sz.bytes == 0 && k + n ≤ 2 ^ 64 && codeHas img (BitVec.ofNat 64 k) n then
            pure (mkAppN (mkConst ``codeHas_tab) #[(← read).imgE, kE, mkNatLit n, toExpr sz, boolRfl, boolRfl, boolRfl])
          else decideK hk
        return some (← rule ``EX.ldrTab w (nm ++ [(`k, kE), (`i, i), (`n, mkNatLit n), (`hea, pA), (`hi, hi), (`hs, hs), (`hk, hk)]))
      -- a longer table: its entries are enumerated without `decide`
      if parts && room == 16384 then
        let far := tableRoom img k sz.bytes
        for n in ([32768, 65536, 131072, 262144, 524288].filter (· < far)) ++ [far] do
          -- first from the bounds of the parts of the index and from its equations alone: proofs whose every step the kernel checks
          -- at once. (For an index that is a multiple of an entry of another table the general search found a proof that the kernel
          -- could not check within the memory limit.)
          let ltE ← mkAppM ``LT.lt #[iN, mkNatLit n]
          let some hi ← (do
            if let some (u, hu) ← numberUpper iN then
              if u < n then return some (mkExpectedPropHint (mkAppN (mkConst ``ub_lt) #[iN, mkNatLit u, mkNatLit n, hu, boolRfl]) ltE)
            if let some h ← numberFact iN ltE then pure (some h) else omegaProve ltE : Y (Option Expr)) | continue
          let hs ← if sz.bytes == 1 then pure hs else do
            match ← numberFact iN (← mkEq (← mkAppM ``HMod.hMod #[iN, mkNatLit sz.bytes]) (mkNatLit 0)) with
            | some h => pure h
            | none => pure hs
          -- the table lies in one piece of the image, so every entry is in the image
          let hk := mkAppN (mkConst ``codeHas_tab) #[(← read).imgE, kE, mkNatLit n, toExpr sz, boolRfl, boolRfl, boolRfl]
          return some (← rule ``EX.ldrTab w (nm ++ [(`k, kE), (`i, i), (`n, mkNatLit n), (`hea, pA), (`hi, hi), (`hs, hs), (`hk, hk)]))
      return none
    -- linear arithmetic first, then a split of the inputs into cases. Bounds from the parts of the index and from the entries of tables only
    -- where both have failed: the caller runs the step again with `tabLong`.
    unless (← getThe ES).tabLong do
      if let some r ← attempt false true then return r
      modifyThe ES fun s => { s with tabOpen := some vs }
      want (.vars vs) m!"table load from {A}"
    if let some r ← attempt true false then return r
    -- the index holds a value of another table: that value is at most the largest entry of its table
    let bounds ← tableBounds A
    unless bounds.isEmpty do
      let r? ← bounds.foldr (fun (fact, proof) k => withFact fact proof k) (attempt true true)
      if let some r := r? then return r
    -- the same with the entries at the stride of the index only
    let r? ← bounds.foldr (fun (fact, proof) k => withFact fact proof k) (do
      let more ← tableBounds A (strided := true)
      if more.isEmpty then return none
      more.foldr (fun (fact, proof) k => withFact fact proof k) (attempt true true))
    if let some r := r? then return r
    want (.vars vs) m!"table load from {A}"
  codeLoad (nm : List (Name × Expr)) (A pA : Expr) (sz : Size) : Y Expr := do
    let some a := wordLit? A | tableLoad nm A pA sz
    let img := (← read).image
    unless codeHas img (BitVec.ofNat 64 a) sz.bytes do throwError "load from {A}, outside the segments"
    let v := wordLit (img.rom.read sz (BitVec.ofNat 64 a)).toNat
    let ty (p : Expr) (h : Expr) := mkExpectedTypeHint h p
    let imgE := (← read).imgE
    let bytesE := mkApp (mkConst ``Size.bytes) (toExpr sz)
    rule ``EX.ldrCode w (nm ++ [(`x, A), (`v, v), (`hea, pA),
      (`hk, ← ty (← mkEq (mkApp3 (mkConst ``codeHas) imgE A bytesE) (mkConst ``true)) boolRfl),
      (`hv, ← ty (← mkEq (mkApp3 (mkConst ``Mem.read) (mkApp (mkConst ``Image.rom) imgE) (toExpr sz) A) v) (← mkEqRefl v))])

/-- One step of the goal `WP ..`. Returns the new goals; `none` at the return address. -/
def stepWP (g : MVarId) (w : WPv) : X (Option (Array MVarId)) := g.withContext do
  if isStop w.pc w.E then return none
  let some a := wordLit? w.pc | throwError "pc {w.pc}"
  let some s ← site a | throwError "no instruction at {a}"
  let hE ← findOk w.E
  modify fun st => { st with steps := st.steps + 1 }
  let act : Y Expr := do
    let h ← exProof hE w s.i
    let mon := match s.i with | .ldar true .. | .stxr .. | .clrex => true | _ => false
    mkNamed (if mon then ``WP.exMon else ``WP.ex) [(`E, w.E), (`img, (← read).imgE), (`G, w.G), (`r, w.r), (`pc, w.pc), (`f, w.f), (`C, w.C), (`Q, w.Q),
      (`hE, hE), (`i, toExpr s.i), (`hi, s.pf), (`h, h)]
  let (pf, new) ← act.run #[]
  if (← IO.getEnv "A64K").isSome then
    -- debugging: let the kernel check this step alone
    let mut pf' := pf
    for m in new do
      let some _ := (← getMCtx).findDecl? m | continue
      let ty ← m.getType
      pf' := pf'.replace fun e => if e == .mvar m then some (mkApp2 (mkConst ``sorryAx [0]) ty (mkConst ``false)) else none
    let t0 ← IO.monoMsNow
    match Kernel.check (← getEnv) (← getLCtx) pf' with
    | .ok _ => pure ()
    | .error e => IO.eprintln s!"KERNEL at {← ppExpr w.pc}: {← (e.toMessageData {}).toString}"
    let t1 ← IO.monoMsNow
    if t1 - t0 > 50 then IO.eprintln s!"kernel {t1 - t0} ms at {← ppExpr w.pc}"
  g.assign pf
  return some new

end Arm64.Prove
