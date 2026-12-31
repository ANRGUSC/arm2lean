import Lean.Environment
import Lean.Replay
/-!
Judges compiled theorems of the proof tool, in a process of its own:

`checkproof SYSROOT_LIB PROJECT_LIB OUT IMAGE_MODULE CONTRACT_MODULE CONTRACT THEOREM_MODULE THEOREM [THEOREM_MODULE THEOREM ...]`

A contract is a Lean file, and a Lean file can change what later text means. So nothing that the contract file defines for
the parser or the elaborator is loaded here: modules are read as plain constants, no initialiser runs, no notation, macro
or option takes part. Then

1. only this project's modules, Lean's own ones and the modules named above may be loaded,
2. Lean's kernel checks every constant of the named modules again, on top of the library alone,
3. the type of each theorem must be, as an expression, one of the claims about the image and the signature of
   IMAGE_MODULE and the contract of CONTRACT_MODULE, or such a claim behind hypotheses,
4. the axioms are collected here, and only the three standard ones pass,
5. the label of a proof is decided here, by `label`.

Prints one line for each theorem: the claim, whether the image has writable data, the label, why the label is not a
stronger one, and the axioms. Exit code 1 and a reason otherwise.

`start-data` (scorecard v1.1) is the label of exactly one statement: `MeetsContractStartData image startData signature contract`,
where `startData` is the list that the importer wrote into IMAGE_MODULE (every writable section of the ELF, whole; a second
reader compares it with the ELF before any proof). That is the claim for any data with one more premise. A proof with any
other premise is judged too, is `conditional`, and its line says why it is not in the class.
-/
open Lean

/-- What the type of a theorem is. -/
inductive Claim where
  /-- `MeetsContract image signature contract` -/
  | meets
  /-- `MeetsContractAnyData image signature contract` -/
  | meetsAny
  /-- `MeetsContractStartData image startData signature contract`, with the generated list -/
  | meetsStart
  /-- `MeetsContractStartData image d signature contract` with any other list -/
  | meetsOther
  /-- one of the four above behind hypotheses -/
  | meetsExtra
  /-- `¬ MeetsContract image signature contract` -/
  | fails
  /-- `Callable image signature contract` -/
  | callable
  /-- `CallableStartData image startData signature contract`, with the generated list -/
  | callableStart
  deriving DecidableEq

inductive Label where
  | unconditional | startData | conditional | contradicted
  /-- not a proof or refutation of the contract: a witness -/
  | none
  deriving DecidableEq

/-- Why a proof is not in a counted class. -/
inductive Why where
  | none | reached | otherList | hypotheses | noWitness
  deriving DecidableEq

/-- The label of a theorem, from its claim, from whether the image has writable data that the function reaches, and from
whether a `CallableStartData` with the generated list was judged in the same call. -/
def label : Claim → (data witness : Bool) → Label × Why
  | .meetsAny, _, _ | .meets, false, _ => (.unconditional, .none)
  | .meets, true, _ => (.conditional, .reached)
  | .meetsStart, _, true => (.startData, .none)
  | .meetsStart, _, false => (.conditional, .noWitness)
  | .meetsOther, _, _ => (.conditional, .otherList)
  | .meetsExtra, _, _ => (.conditional, .hypotheses)
  | .fails, _, _ => (.contradicted, .none)
  | .callable, _, _ | .callableStart, _, _ => (.none, .none)

/-- `start-data` is the label of the one statement with the generated list, and only beside its witness. -/
theorem label_startData (c : Claim) (d w : Bool) : (label c d w).1 = .startData ↔ c = .meetsStart ∧ w = true := by
  cases c <;> cases d <;> cases w <;> simp [label]

/-- How `tools/prove/core.py` labelled the two older claims before this function existed (commit 59eb175, lines 279 to 281):
`conditional` for `MeetsContract` about an image with writable data, `unconditional` otherwise. -/
def labelBefore (meets data : Bool) : Label := if meets && data then .conditional else .unconditional

/-- The two older claims are labelled as before, whatever else is judged with them. -/
theorem label_before (d w : Bool) :
    (label .meets d w).1 = labelBefore true d ∧ (label .meetsAny d w).1 = labelBefore false d := by
  cases d <;> cases w <;> simp [label, labelBefore]

/-- Nothing but a proof of one of the two older claims is `unconditional`. -/
theorem label_unconditional (c : Claim) (d w : Bool) :
    (label c d w).1 = .unconditional ↔ c = .meetsAny ∨ c = .meets ∧ d = false := by
  cases c <;> cases d <;> cases w <;> simp [label]

def Claim.text : Claim → String
  | .meets => "meets" | .meetsAny => "meets any data" | .meetsStart => "meets start data"
  | .meetsOther => "meets other data" | .meetsExtra => "meets under hypotheses" | .fails => "fails"
  | .callable => "callable" | .callableStart => "callable start data"

def Label.text : Label → String
  | .unconditional => "unconditional" | .startData => "start-data" | .conditional => "conditional"
  | .contradicted => "contradicted" | .none => "-"

def Why.text : Why → String
  | .none => "-"
  | .reached => "premise: start values of the ranges that this function reaches, not of every writable section"
  | .otherList => "premise: a list that is not the generated start data"
  | .hypotheses => "premise: hypotheses in front of the claim"
  | .noWitness => "no input is shown to fit beside the start data"

def standard : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- A list written out: `List.cons` and `List.nil` only at the top. -/
partial def isListLit (e : Expr) : Bool :=
  e.isAppOfArity ``List.nil 1 || (e.isAppOfArity ``List.cons 3 && isListLit e.appArg!)

/-- What stands behind all hypotheses. -/
def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

/-- Every axiom that `c` depends on. -/
partial def axiomsOf (env : Kernel.Environment) (c : Name) : IO (List Name) := do
  let mut seen : NameHashSet := {}
  let mut todo := #[c]
  let mut out := []
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw <| .userError s!"unknown constant {n}"
    if ci matches .axiomInfo _ then out := n :: out
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do todo := todo.push m
    if let .inductInfo i := ci then todo := todo ++ i.ctors
  return out

def judge (args : List String) : IO Unit := do
  let sys :: lib :: out :: im :: cm :: con :: thms := args | throw <| .userError "usage: see CheckMain.lean"
  let rec pairs : List String → IO (List (Name × Name))
    | m :: t :: r => return (m.toName, t.toName) :: (← pairs r)
    | [] => return []
    | _ => throw <| .userError "a theorem needs its module and its name"
  let thms ← pairs thms
  let (im, cm, con) := (im.toName, cm.toName, con.toName)
  searchPathRef.set [sys, lib, out]
  let base ← importModules #[{ module := `Arm64.Prove }, { module := `CC2Lean }] {}
  let all ← importModules (#[{ module := `Arm64.Prove }, { module := im }, { module := cm }] ++ thms.toArray.map fun t => { module := t.1 }) {}
  let known : NameHashSet := base.header.moduleNames.foldl (·.insert ·) {}
  let own := im :: cm :: thms.map (·.1)
  let mut new : Std.HashMap Name ConstantInfo := {}
  let mut from_ : NameMap Name := {}
  for m in all.header.moduleNames, d in all.header.moduleData do
    if known.contains m then continue
    unless own.contains m do throw <| .userError s!"module {m} doesn't belong here"
    for c in d.constants do
      new := new.insert c.name c
      from_ := from_.insert c.name m
  let env ← base.toKernelEnv.replay new
  let image := im ++ `image; let signature := im ++ `signature
  for (c, m) in [(image, im), (signature, im), (con, cm)] do
    unless from_.find? c == some m do throw <| .userError s!"{c} isn't from {m}"
  let some (.defnInfo v) := env.find? image | throw <| .userError "no image"
  unless v.value.isAppOfArity `Arm64.Machine.Image.mk 4 do throw <| .userError "the image is not a literal"
  let data := !v.value.appArg!.isAppOf ``List.nil
  -- the generated list of the image module, if it has one
  let start := im ++ `startData
  let fixed := match env.find? start with
    | some (.defnInfo d) => from_.find? start == some im && isListLit d.value
    | _ => false
  let claim (f : Name) := mkApp3 (mkConst f) (mkConst image) (mkConst signature) (mkConst con)
  let (meets, any) := (claim `Arm64.Machine.MeetsContract, claim `Arm64.Machine.MeetsContractAnyData)
  -- the list of a claim that has one, if the rest of it is about this image, signature and contract
  let listOf (f : Name) (e : Expr) : Option Expr :=
    if e.isAppOfArity f 4 && e.getArg! 0 == mkConst image && e.getArg! 2 == mkConst signature && e.getArg! 3 == mkConst con
    then some (e.getArg! 1) else none
  let generated (l : Expr) := fixed && l == mkConst start
  let classify (t : Expr) : Option Claim :=
    if t == meets then some .meets
    else if t == any then some .meetsAny
    else if t == mkNot meets then some .fails
    else if t == claim `Arm64.Machine.Callable then some .callable
    else if let some l := listOf `Arm64.Machine.MeetsContractStartData t then some (if generated l then .meetsStart else .meetsOther)
    else if let some l := listOf `Arm64.Machine.CallableStartData t then (if generated l then some .callableStart else none)
    else
      let b := conclusion t
      if t.isForall && !b.hasLooseBVars && (b == meets || b == any || (listOf `Arm64.Machine.MeetsContractStartData b).isSome)
      then some .meetsExtra else none
  let mut found := #[]
  for (m, t) in thms do
    unless from_.find? t == some m do throw <| .userError s!"{t} isn't from {m}"
    let some (.thmInfo ti) := env.find? t | throw <| .userError s!"{t} is no theorem"
    let some what := (if ti.levelParams.isEmpty then classify ti.type else none) | throw <| .userError s!"{t} claims something else"
    let ax ← axiomsOf env t
    if let some a := ax.find? (!standard.contains ·) then throw <| .userError s!"{t} uses the axiom {a}"
    found := found.push (what, ax)
  let witness := found.any (·.1 == .callableStart)
  for (what, ax) in found do
    let (lab, why) := label what data witness
    IO.println s!"{what.text}; {if data then "data" else "no data"}; {lab.text}; {why.text}; {", ".intercalate (ax.map toString).mergeSort}"

def main (args : List String) : IO UInt32 := do
  try judge args; return 0
  catch e => IO.println s!"refused: {e}"; return 1
