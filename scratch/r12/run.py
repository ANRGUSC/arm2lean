#!/usr/bin/env python3
"""Review of pull request 12 (agent rv-d34): own functions, none derived from a cohort function. NOT FOR MERGING. usage: run.py LABEL CASE..."""
import json, os, pathlib, random, re, shutil, subprocess as sp, sys, time
R = pathlib.Path.cwd(); O = R / 'build/r12'; O.mkdir(parents=True, exist_ok=True)
CL = shutil.which('clang-18') or 'clang'; LD = shutil.which('ld.lld-18') or 'ld.lld'
rnd = random.Random(20261231)
def runs(n, top, hi=9, first=0):
    s = sorted(rnd.sample(range(first + 1, top), n - 1)); out, old = [], -1
    for a in [first] + s:
        v = rnd.choice([k for k in range(hi) if k != old]); out.append((a, v)); old = v
    return out
def at(rs, x, d=0):
    for a, v in rs: d = v if a <= x else d
    return d
def arr(name, t, vs): return f'static const {t} {name}[{len(vs)}] = {{' + ','.join(map(str, vs)) + '};\n'
def lst(rs): return '[' + ', '.join(f'({a}, {v})' for a, v in rs) + ']'
C = {}
def case(name, c, defs, value, pre='true'):
    lean = f'''import CC2Lean
open CC2Lean
namespace {name}
set_option maxRecDepth 100000
{defs}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [x], [] => {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [x], [] => o.ret.toNat == {value}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
end {name}
'''
    C[name] = (c, lean)
H = '#include <stdint.h>\n'
FOLD = 'def paint (p : Nat) : Nat := bands.foldl (fun old b => if p < b.1 then old else b.2) 0'
# 1. a fence painted in 300 bands; the last entry of the list is a second coat that covers all from metre 4000 on, so the list is not in order
b = runs(300, 6000); coat = b + [(4000, 5)]
case('fence_coat', H + arr('paint', 'uint8_t', [at(b, x) for x in range(4000)]) + 'uint32_t fence_coat(uint32_t m) { return m < 4000 ? paint[m] : 5; }',
     f'def bands : List (Nat × Nat) := {lst(coat)}\n{FOLD}', 'paint x.toNat', 'x.toNat < 2 ^ 32')
# 1b. the same with 200 bands: below the gate
s = runs(200, 6000)
case('fence_few', H + arr('paint', 'uint8_t', [at(s, x) for x in range(4000)]) + 'uint32_t fence_few(uint32_t m) { return m < 4000 ? paint[m] : 5; }',
     f'def bands : List (Nat × Nat) := {lst(s + [(4000, 5)])}\n{FOLD}', 'paint x.toNat', 'x.toNat < 2 ^ 32')
# 1c. only the second coat matters: the whole fence
case('fence_all', H + 'uint32_t fence_all(uint32_t m) { return 5; }', f'def bands : List (Nat × Nat) := {lst(b + [(0, 5)])}\n{FOLD}', 'paint x.toNat', 'x.toNat < 2 ^ 32')
# 2. in order, 255 and 256 bands, last band goes on for ever
for n in (255, 256):
    q = runs(n, 4000)
    case(f'path_{n}', H + arr('tone', 'uint8_t', [at(q, x) for x in range(4096)]) + f'uint32_t path_{n}(uint32_t m) {{ return m < 4096 ? tone[m] : {q[-1][1]}; }}',
         f'def bands : List (Nat × Nat) := {lst(q)}\n{FOLD}', 'paint x.toNat', 'x.toNat < 2 ^ 32')
# 3. starts beyond the inputs that pre allows
f = runs(300, 9000)
case('far_bands', H + arr('tone', 'uint8_t', [at(f, x) for x in range(4096)]) + 'uint32_t far_bands(uint32_t m) { return tone[m & 4095]; }',
     f'def bands : List (Nat × Nat) := {lst(f)}\n{FOLD}', 'paint x.toNat', 'x.toNat < 4096')
# 4. the argument is a part of the input, and the last band goes on for ever
g = runs(300, 2000)
case('half_metre', H + arr('tone', 'uint8_t', [at(g, x // 2) for x in range(4096)]) + f'uint32_t half_metre(uint32_t m) {{ return m < 4096 ? tone[m] : {g[-1][1]}; }}',
     f'def bands : List (Nat × Nat) := {lst(g)}\n{FOLD}', 'paint (x.toNat / 2)', 'x.toNat < 2 ^ 32')
# 5. a list of lists whose later list starts below the end of the one before
p1, p2 = runs(150, 3000), runs(150, 4090, first=2500)
case('two_crews', H + arr('tone', 'uint8_t', [at(p1 + p2, x) for x in range(4096)]) + 'uint32_t two_crews(uint32_t m) { return m < 4096 ? tone[m] : 0; }',
     f'def crew1 : List (Nat × Nat) := {lst(p1)}\ndef crew2 : List (Nat × Nat) := {lst(p2)}\ndef crews : List (List (Nat × Nat)) := [crew1, crew2]\n'
     'def paint (p : Nat) : Nat := if p < 4096 then crews.foldl (fun k c => c.foldl (fun k b => if b.1 ≤ p then b.2 else k) k) 0 else 0', 'paint x.toNat', 'x.toNat < 2 ^ 32')
# 6. a list of 256 numbers that is no list of runs
w = [rnd.randrange(65536) for _ in range(256)]
case('key_tab', H + arr('keys', 'uint16_t', w) + 'uint32_t key_tab(uint32_t k) { return keys[k & 255] ^ 21u; }',
     f'def keys : List Nat := [{", ".join(map(str, w))}]', '(keys.getD (x.toNat % 256) 0) ^^^ 21', 'x.toNat < 2 ^ 32')
# 7. a field of a record of 8 bytes, 5000 records, 400 bands; true, and three wrong contracts
z = runs(400, 5000, hi=7)
src = H + 'static const struct { uint32_t cost; uint8_t kind; uint8_t flag; uint16_t year; } posts[5000] = {' + ','.join(f'{{{70000 + x},{at(z, x)},{200 + x % 50},{1900 + x % 90}}}' for x in range(5000)) + '};\n'
def posts(n, zz, rest): case(n, src + f'uint32_t {n}(int32_t m) {{ return m < 0 || m >= 5000 ? 9 : posts[m].kind; }}',
     f'def bands : List (Nat × Nat) := {lst(zz)}\n{FOLD}\ndef kind (v : BitVec 32) : Nat := {rest}', 'kind (x.truncate 32)', 'x.toNat < 2 ^ 32')
ok = 'if v.toNat < 5000 then paint v.toNat else 9'
posts('post_kind', z, ok)
i = next(i for i in range(100, 390) if z[i + 1][0] - z[i][0] > 3)
posts('wrong_start', z[:i] + [(z[i][0] + 1, z[i][1])] + z[i + 1:], ok)
posts('wrong_kind', z[:i] + [(z[i][0], (z[i][1] + 1) % 7 if (z[i][1] + 1) % 7 not in (z[i - 1][1], z[i + 1][1]) else 8)] + z[i + 1:], ok)
posts('wrong_sign', z, 'if v.toInt < 5000 then paint v.toNat else 9')      # below zero: the last band, not 9
posts('wrong_end', z, 'if v.toNat < 5001 then paint v.toNat else 9')       # metre 5000

# 8. longer lists, not in order: a second coat over all (long_all), over the far part (long_coat), and a list whose second coat is a step of its own (long_twice)
for n in (600, 1200, 1900, 3500):
    q = runs(n, 60000)
    d = f'def bands : List (Nat × Nat) := {lst(q + [(0, 5)])}\n{FOLD}'
    case(f'long_all_{n}', H + f'uint32_t long_all_{n}(uint32_t m) {{ return 5; }}', d, 'paint x.toNat', 'x.toNat < 2 ^ 32')
    case(f'long_cond_{n}', H + f'uint32_t long_cond_{n}(uint32_t m) {{ return 5; }}', d, '(if paint x.toNat = 5 then 5 else 6)', 'x.toNat < 2 ^ 32')
    case(f'long_coat_{n}', H + arr('tone', 'uint8_t', [at(q, x) for x in range(4000)]) + f'uint32_t long_coat_{n}(uint32_t m) {{ return m < 4000 ? tone[m] : 5; }}',
         f'def bands : List (Nat × Nat) := {lst(q + [(4000, 5)])}\n{FOLD}', 'paint x.toNat', 'x.toNat < 2 ^ 32')
tag, names = sys.argv[1], sys.argv[2:] or list(C)
res = open(pathlib.Path(os.environ.get('ADHOC_OUT', O)) / f'{tag}.txt', 'a')
for n in names:
    c, lean = C[n]; d = O / tag / n; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    (d / 'c.c').write_text(c); (d / 'c.lean').write_text(lean); (d / 'c.json').write_text((R / 'examples/functions/contracts/ctl_small.json').read_text().replace('ctl_small', n).replace('i32', 'u32'))
    sp.run([CL, '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', d / 'c.c', '-o', d / 'c.o'], check=True)
    sp.run([LD, '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', R / 'bench/image.ld', '-e', n, '-u', n, d / 'c.o', '-o', d / 'c.elf'], check=True)
    t = time.time()
    r = sp.run([sys.executable, '-m', 'tools.prove', '--elf', d / 'c.elf', '--signature', d / 'c.json', '--contract', d / 'c.lean', '--name', f'{n}.contract', '--out', d, '--seconds', '150'],
               cwd=R, capture_output=True, text=True, env={**os.environ, 'A64LOG': str(d / 'log')})
    try:
        j = json.loads(r.stdout[r.stdout.index('{'):r.stdout.rindex('}') + 1].strip().split('\n')[-1]); label, cause = j.get('label'), str(j.get('cause', ''))[:110]
    except Exception: label, cause = 'no row', (r.stdout + r.stderr)[-300:].replace('\n', ' ')
    log = (d / 'log').read_text() if (d / 'log').exists() else ''
    notes = [k for k in ('runs: the argument is not the input', 'runs: not in order', 'runs: a start beyond', 'runs start between', 'cut: one number below', 'bounds: numbers of the contract', 'tt: runs: checked') if k in log]
    print(tag, n, label, round(time.time() - t, 1), cause, notes, file=res, flush=True); print(tag, n, label, round(time.time() - t, 1), flush=True)
