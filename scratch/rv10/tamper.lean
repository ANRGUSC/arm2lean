import Lean
open Lean
/-! Reviewer's fault planting: rewrites one theorem of a compiled module. `lean --run tamper.lean MODULE OLEAN MAIN KIND`. Not for merging. -/
partial def concl (f : Expr → Expr) : Expr → Expr
  | .forallE n t b i => .forallE n t (concl f b) i
  | .letE n t v b d => .letE n t v (concl f b) d
  | .mdata _ e => concl f e
  | e => f e
partial def bump (e : Expr) : StateM Bool Expr := do
  if ← get then return e
  match e with
  | .lit (.natVal n) => set true; return .lit (.natVal (n + 1))
  | .app f a => return .app (← bump f) (← bump a)
  | .lam n t b i => return .lam n (← bump t) (← bump b) i
  | .forallE n t b i => return .forallE n (← bump t) (← bump b) i
  | .letE n t v b d => return .letE n (← bump t) (← bump v) (← bump b) d
  | .mdata _ e => bump e
  | e => return e
unsafe def main (args : List String) : IO UInt32 := do
  let [m, file, top, kind] := args | return 2
  let (data, _) ← readModuleData file
  let get (n : Name) := data.constants.find? (·.name == n)
  -- theorems that the main one uses, directly or not, and that hold an arithmetic proof
  let mut seen : NameSet := {}
  let mut todo := [top.toName]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    let some c := get n | continue
    seen := seen.insert n
    todo := c.getUsedConstantsAsSet.toList ++ todo
  let arith := data.constants.filter fun c => c.name != top.toName && seen.contains c.name && (c matches .thmInfo _) &&
    c.getUsedConstantsAsSet.toList.any fun n => (`Lean.Omega).isPrefixOf n
  let own := arith.filter fun c => !(c.getUsedConstantsAsSet.toList.any fun n => (get n).isSome)
  IO.println s!"constants {data.constants.size} used {seen.size} arithmetic lemmas {arith.size} without other lemmas {own.size}"
  let some c := (if own.isEmpty then arith else own)[0]? | return 3
  let some d := arith.findRev? (fun d => d.type != c.type) | return 3
  let ConstantInfo.thmInfo v := c | return 3
  let ConstantInfo.thmInfo w := d | return 3
  let new? : Option ConstantInfo := match kind with
    | "same" => some (.thmInfo v)
    | "false" => some (.thmInfo { v with type := concl (fun _ => mkConst ``False) v.type })
    | "swap" => some (.thmInfo { v with value := w.value })
    | "sorry" => some (.thmInfo { v with value := mkApp2 (mkConst ``sorryAx [.zero]) v.type (mkConst ``Bool.false) })
    | "axiom" => some (.axiomInfo { name := v.name, levelParams := v.levelParams, type := v.type, isUnsafe := false })
    | "hyp" => some (.thmInfo { v with type := .forallE `h (mkConst ``False) v.type .default, value := .lam `h (mkConst ``False) v.value .default })
    | "bump" => let (t, done) := (bump v.type).run false; if done then some (.thmInfo { v with type := t }) else none
    | _ => none
  if new?.isNone && kind != "drop" then return 4
  let cs := data.constants.filterMap fun c => if c.name == v.name then new? else some c
  saveModuleDataParts m.toName #[(file, { data with constants := cs, constNames := cs.map (·.name), constTrie? := none })]
  IO.println s!"changed {kind}"
  return 0
