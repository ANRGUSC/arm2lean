import Lean
/-! Measurement only: how many objects the theorems of a compiled module have, alone and shared with each other. Numbers only. -/
open Lean
unsafe def distinct (es : Array Expr) : Nat := Id.run do
  let mut seen : Std.HashSet USize := {}
  let mut todo := es
  while !todo.isEmpty do
    let e := todo.back!; todo := todo.pop
    let p := ptrAddrUnsafe e
    if seen.contains p then continue
    seen := seen.insert p
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ d b _ | .forallE _ d b _ => todo := (todo.push d).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return seen.size
unsafe def main (args : List String) : IO Unit := do
  let (m, _) ← readModuleData args[0]!
  IO.println s!"file MB {(← System.FilePath.metadata args[0]!).byteSize / 1000000}"
  let es := m.constants.flatMap fun c => #[c.type] ++ (match c with | .thmInfo v => #[v.value] | .defnInfo v => #[v.value] | _ => #[])
  IO.println s!"constants {m.constants.size} objects as stored {distinct es}"
  let t ← IO.monoMsNow
  let es' := ShareCommon.shareCommon' es
  IO.println s!"objects shared {distinct es'} in {(← IO.monoMsNow) - t} ms"
  let szs := (es.map fun e => distinct #[e]).qsort (· > ·)
  IO.println s!"largest {szs.toList.take 12}"
