"""Measurement only, not for merging. prof.py VARIANT edits the tree: `clock` puts clocks around the prover's functions, `native` compiles
the prover to machine code and loads it. Each variant writes seconds and busy cores per attempt."""
import re, sys, pathlib
P = pathlib.Path('Arm64/Prove'); var = sys.argv[1].split('+')
def sub(f, a, b, n=1):
    t = (P / f).read_text()
    if t.count(a) < 1: print('no place for a clock:', f, a[:50]); return
    (P / f).write_text(t.replace(a, b, n))
c = pathlib.Path('tools/prove/core.py'); t = c.read_text()
t = t.replace("    seen = {'peak': 0, 'why': None}\n", '''    seen = {'peak': 0, 'why': None}
    import json as J
    ev = open(os.environ['CPUFILE'], 'a'); ev.write(f"start {time.monotonic():.2f} {pathlib.Path(str(cmd[-1])).name} {pathlib.Path(str(cmd[0])).name}\\n")
    def cpu(ids):
        d = {}
        for i in ids:
            try:
                for th in os.listdir(f'/proc/{i}/task'):
                    s = pathlib.Path('/proc', str(i), 'task', th, 'stat').read_text().rsplit(')', 1)[1].split()
                    d[th] = (int(s[11]) + int(s[12])) / 100
            except (OSError, IndexError): pass
        return d
''')
t = t.replace("            k += 1\n", '''            k += 1
            if k % 10 == 1: ev.write(f"cpu {time.monotonic():.2f} {seen['peak'] // 1024} {J.dumps(cpu(ids))}\\n")
''')
t = t.replace("    why = seen['why']\n", "    why = seen['why']; ev.write(f'end {time.monotonic():.2f} {why} {p.returncode}\\n'); ev.close()\n")
if 'clock' in var: t = t.replace('LIMIT_S, LIMIT_MB, CORES = 300,', 'LIMIT_S, LIMIT_MB, CORES = 700,').replace("f'-M{LIMIT_MB}', *args", "f'-M{LIMIT_MB}', '-Dprofiler=true', '-Dprofiler.threshold=1000000', *args")
if 'native' in var:
    l = pathlib.Path('lakefile.toml'); s = l.read_text()
    l.write_text(s.replace('name = "Arm64"\n', 'name = "Arm64"\nprecompileModules = true\n', 1))
    t = t.replace("    return limited(['lean', ", "    return limited(['lean', *(plugins() if 'import Arm64.Prove\\n' in pathlib.Path(args[-1]).read_text() else []), ")
    t = t.replace("def lean(args, path, seconds):", '''def plugins():
    seen = []
    def go(m):
        f = ROOT / (m.replace('.', '/') + '.lean')
        if m in seen or not m.startswith('Arm64') or not f.exists(): return
        for i in re.findall(r'^(?:public )?import (\\S+)', f.read_text(), re.M): go(i)
        if m not in seen: seen.append(m)
    go('Arm64.Prove')
    fs = [LIB / f"arm2lean_{m.replace('.', '_')}.so" for m in seen]
    return [f'--plugin={f}' for f in fs if f.exists()]


def lean(args, path, seconds):''')
c.write_text(t)
if 'clock' not in var: sys.exit()
sub('Values.lean', '/-- Debug output, to the file', '''initialize profH : IO.Ref (Option IO.FS.Handle) ← do
  match ← IO.getEnv "CMPROF" with
  | none => IO.mkRef none
  | some f => IO.mkRef (some (← IO.FS.Handle.mk f .append))
def profEv (n : String) (b : String) : BaseIO Unit := do
  if let some h ← profH.get then
    let tid ← IO.getTID; let t ← IO.monoNanosNow
    discard <| (h.putStrLn s!"{tid}|{n}|{t}|{b}").toBaseIO
def timed {m : Type → Type} {α : Type} [Monad m] [MonadFinally m] [MonadLiftT BaseIO m] (n : String) (act : m α) : m α := do
  profEv n "1"
  try act finally profEv n "0"

/-- Debug output, to the file''')
def clock(f, name, label=None):
    t = (P / f).read_text(); label = label or name
    m = re.search(r'(?:def |\n  )' + re.escape(name) + r' [^\n]*?', t)
    m = m and re.compile(r':= (?=(?:g\.withContext )?do\n)').search(t, m.start())
    if not m: print('no place for a clock:', f, name); return
    (P / f).write_text(t[:m.end()] + f'timed "{label}" <| ' + t[m.end():])
for f, ns in {'Drive.lean': ['omegaProve', 'decideP', 'next', 'resolve', 'natFacts', 'symLoad', 'tableLoad'],
              'TruthTac.lean': ['truthProve'], 'Exec.lean': ['evC', 'normRegs', 'normC'],
              'LoopTac.lean': ['planLoop', 'startLoop', 'closeLoop', 'leaveLoop', 'summaryDue'], 'LoopLater.lean': ['laterDue'],
              'Main.lean': ['absorb', 'evalFacts', 'dropClosed', 'refuteFacts', 'splitFor', 'exponents', 'adopt', 'outList', 'prepare', 'solveValue',
                            'omegaWords', 'explicitLists', 'allBelow', 'wholeList', 'byTruth', 'simpWith', 'lengthWords']}.items():
    for n in ns: clock(f, n)
M = 'Main.lean'
sub(M, 'elab "a64_post" : tactic => do', 'elab "a64_post" : tactic => timed "a64_post" do')
sub(M, 'elab "a64_solve" : tactic => do', 'elab "a64_solve" : tactic => timed "a64_solve" do')
sub(M, '(← stepWP g w)', '(← timed "step" (stepWP g w))')
sub(M, "  let (ty, h) := ShareCommon.shareCommon' (ty, h)\n", "  let (ty, h) ← timed \"iso share\" (do let r := ShareCommon.shareCommon' (ty, h); if r.1.isSort then return r else return r)\n")
sub(M, 'let h ← g.withContext <| auxThm "path" ty h', 'let h ← timed "iso theorem" (g.withContext <| auxThm "path" ty h)')
sub(M, 'match ← IO.wait t with', 'match ← timed "wait for path" (IO.wait t) with')
sub(M, '    let finish (g : MVarId) : X Unit := do\n', '    let finish (g : MVarId) : X Unit := timed "leaf" do\n')
sub(M, 'let (_, st) ← if mode == .summaries', 'let (_, st) ← timed "run" <| if mode == .summaries')
sub(M, '      a64Log fun _ => return s!"{note}, since', '      profEv s!"mark {note}" "2"\n      a64Log fun _ => return s!"{note}, since')
sub(M, 'let act (env : Environment) : EIO Exception Environment := do', 'let act (env : Environment) : EIO Exception Environment := do\n    profEv "chain" "1"')
sub(M, '      | .error e => throw (.error .missing (e.toMessageData opts))\n    return env', '      | .error e => throw (.error .missing (e.toMessageData opts))\n    profEv "chain" "0"\n    return env')
sub(M, '  c.atomically do', '  profEv "submit" "3"\n  c.atomically do')
sub(M, '    let ls ← loopStat.get\n', '''    if let some h ← profH.get then
      h.putStrLn s!"done {st.steps} {st.paths} {st.omegas}"; h.flush
    let ls ← loopStat.get
''')

# omega: result, milliseconds, whether the same question was asked before (hash of the goal and of all facts), and the stage that answered
if 'omega' in var:
    D = 'Drive.lean'
    sub(D, '/-- Linear arithmetic with all facts of the context. Words are read as numbers. -/', """initialize omStage : IO.Ref (Std.HashMap UInt64 String) ← IO.mkRef {}
def omSay (stage : String) (t0 : Nat) (ok : Bool) : BaseIO Unit := do
  profEv s!"om {stage} {if ok then 1 else 0} {(← IO.monoMsNow) - t0}" "4"
def omT {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] (stage : String) (act : m (Option Expr)) : m (Option Expr) := do
  let t0 ← (IO.monoMsNow : BaseIO _)
  let r ← act
  (omSay stage t0 r.isSome : BaseIO _)
  return r

/-- Linear arithmetic with all facts of the context. Words are read as numbers. -/""")
    sub(D, '    core near p : Y (Option Expr))', '    omT "near" (core near p) : Y (Option Expr))')
    sub(D, 'if let some r ← big fs0 p true then return some r', 'if let some r ← omT "big1" (big fs0 p true) then return some r')
    sub(D, 'if let some r ← normal fs0 p then return some r', 'if let some r ← omT "normal" (normal fs0 p) then return some r')
    sub(D, 'if let some r ← core fs0 p then return some r', 'if let some r ← omT "core0" (core fs0 p) then return some r')
    sub(D, 'if let some r ← big fs0 p then return some r', 'if let some r ← omT "big2" (big fs0 p) then return some r')
    sub(D, 'if fs.length != n0 then if let some r ← core fs p then return some r', 'if fs.length != n0 then if let some r ← omT "core1" (core fs p) then return some r')
    sub(D, '    fs := (← iteFacts ps) ++ fs\n', '    let tI ← IO.monoMsNow\n    fs := (← iteFacts ps) ++ fs\n')
    sub(D, '    -- two fields that do not overlap\n', '    omSay "iteops" tI false\n    let tF ← IO.monoMsNow\n    -- two fields that do not overlap\n')
    sub(D, '    -- a rotated word that is small', '    omSay "fields" tF false\n    -- a rotated word that is small')
    sub(D, 'let clz ← (← clzFacts raw).mapM (asNat ·)', 'let tC ← IO.monoMsNow\n    let clz ← (← clzFacts raw).mapM (asNat ·)')
    sub(D, 'let quots ← quotFacts raw fun p => core fs0 p', 'omSay "clz" tC false\n    let tQ ← IO.monoMsNow\n    let quots ← quotFacts raw fun p => omT "quotcore" (core fs0 p)')
    sub(D, 'let (inv, prods) ← inverseFacts raw', 'omSay "quot" tQ false\n    let tV ← IO.monoMsNow\n    let (inv, prods) ← inverseFacts raw')
    sub(D, '    if fs.length == n0 && (ops.isEmpty || ops.size > 6) then return none', '    omSay "inv" tV false\n    if fs.length == n0 && (ops.isEmpty || ops.size > 6) then return none')
    sub(D, 'let h? ← match ← omegaProveIn p [] with', """let pp ← instantiateMVars p
  let mut hh : UInt64 := pp.hash
  for d in ← getLCtx do unless d.isImplementationDetail do hh := mixHash hh (← instantiateMVars d.type).hash
  let st ← getThe ES
  let zone := s!"{if st.probing then "plan" else "path"}"
  let tq ← IO.monoMsNow
  let h? ← match ← omT s!"all{zone}" (omegaProveIn p []) with""")
    sub(D, '      if first.isEmpty then pure none else omegaProveIn p first', '      if first.isEmpty then pure none else omT "again" (omegaProveIn p first)')
    sub(D, '  let some h := h? | return none\n  unless ← withS', '  profEv s!"oq {hh} {if h?.isSome then 1 else 0} {(← IO.monoMsNow) - tq} {pp.hash}" "5"\n  let some h := h? | return none\n  unless ← withS')
