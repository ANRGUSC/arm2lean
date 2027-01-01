"""Contracts and ELFs of the reviewer's attacks and controls, written into scratch/r/x. Run where clang is."""
import json, pathlib, shutil, subprocess as sp, sys
R = pathlib.Path(__file__).resolve().parents[2]; X = R / 'scratch/r/x'; E = R / 'examples/functions'
for d in ('elf', 'contracts'): (X / d).mkdir(parents=True, exist_ok=True)
def elf(fn):
    o = X / f'{fn}.o'
    sp.run(['/usr/bin/clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', R / 'scratch/r/att.c', '-o', o], check=True)
    sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', R / 'bench/image.ld', '-e', fn, '-u', fn, o, '-o', X / f'elf/{fn}.elf'], check=True); o.unlink()
def put(name, text, sig, src):
    (X / f'contracts/{name}.lean').write_text(text); (X / f'contracts/{name}.json').write_text(json.dumps(sig))
    if src != X / f'elf/{name}.elf': shutil.copyfile(src, X / f'elf/{name}.elf')
def walk(ns, state, step, done, n, m, pat, regs, first, post, wit, regsout=None, extra=''):
    out = f', o.regions' if regsout else ''
    return f"""import CC2Lean
open CC2Lean
namespace {ns}
abbrev State := {state}
def step {step}
def done {done}
def stops (g : Nat) (a : Nat) : Nat → State → Bool
  | 0, s => done g a s
  | n + 1, s => done g a s || stops g a n (step g a s)
def final (g : Nat) (a : Nat) : Nat → State → State
  | 0, s => s
  | n + 1, s => if done g a s then s else final g a n (step g a s)
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {pat}, {regs} => {extra}stops {first[0]} {first[1]} {n} {first[2]}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions{out} with
  | {pat}, {regs}{', ' + regsout if regsout else ''} => let f := final {first[0]} {first[1]} {m} {first[2]}
    {post}
  | _, _{', _' if regsout else ''} => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{wit}⟩, by decide⟩
end {ns}
"""
U = lambda *k: {'params': [{'kind': x} if x != 'r' else {'kind': 'region', 'mode': 'inout'} for x in k[:-1]], 'returns': k[-1]}
for f in ('candle', 'savings', 'seats'): elf(f)
def candle(name, n, m, sub='7'):
    put(name, walk(name, 'Nat', f'(_g _a : Nat) (s : State) : State := (s + 2 ^ 32 - {sub}) % 2 ^ 32', '(_g _a : Nat) (s : State) : Bool := s < 40', n, m, '[x]', '[]', ('0', '0', 'x.toNat'), 'o.ret.toNat == f', '[50], []'), U('u32', 'u32'), X / 'elf/candle.elf')
candle('candle60', 60, 60); candle('candle66', 66, 66); candle('candle80', 80, 80)
candle('wrong_candle66', 66, 65); candle('wrong_candle80', 80, 79)
def savings(name, mod, goal='goal.toNat', N=3):
    put(name, walk(name, 'Nat', f'(_g a : Nat) (s : State) : State := (s * 3 + a){mod}', '(g _a : Nat) (s : State) : Bool := s / 2 ^ 64 ≥ g', N, N, '[lo, hi, goal, add]', '[]', (goal, 'add.toNat', '(lo.toNat + 2 ^ 64 * hi.toNat)'), 'o.ret.toNat == f % 2 ^ 64', '[1, 1, 2, 5], []'), U('u64', 'u64', 'u64', 'u64', 'u64'), X / 'elf/savings.elf')
savings('savings', ' % 2 ^ 128')
for k in (1, 2, 4, 5): savings(f'savings{k}', ' % 2 ^ 128', N=k)
savings('wrong_savings', '')
def seats(name, odd='(s.1 - 3, (s.2.1 + 1) % 256, s.2.2)'):
    put(name, walk(name, 'Nat × Nat × Nat', f'(_g _a : Nat) (s : State) : State := if s.1 % 2 == 1 then {odd} else (s.1 / 2, s.2.1, (s.2.2 + 2) % 256)', '(_g _a : Nat) (s : State) : Bool := s.1 ≤ 9', 3, 3, '[n]', '[b, h]', ('0', '0', '(n.toNat, le b, le h)'),
        "o.ret.toNat == f.1 && b' == bytes 1 f.2.1 && h' == bytes 1 f.2.2", '[12], [[0], [0]]', "[b', h']", 'b.length == 1 && h.length == 1 && '), U('u32', 'r', 'r', 'u32'), X / 'elf/seats.elf')
seats('seats'); seats('wrong_seats', '(s.1 - 3, (s.2.1 + (if s.1 == 11 then 2 else 1)) % 256, s.2.2)')
# wrong contracts on the examples of the pull request: the two that came with the set, and five that differ from the truth for few inputs only
def var(name, of, *reps):
    t = (E / f'contracts/{of}.lean').read_text()
    for a, b in reps:
        assert t.count(a) == 1, (name, a, t.count(a)); t = t.replace(a, b)
    put(name, t.replace(f'namespace {of}', f'namespace {name}').replace(f'end {of}', f'end {name}'), json.loads((E / f'contracts/{of}.json').read_text()), E / f'elf/{of}.elf')
if (E / 'contracts/tile_square.lean').exists():
    var('wrong_tile_bound', 'tile_square', ('=> stops 10', '=> stops 11'))
    var('wrong_pond_late', 'pond_days', ('let f := final rain.toNat 6 (level.toNat, le days)', 'let f := step rain.toNat (final rain.toNat 6 (level.toNat, le days))'))
    var('wrong_ball_rare', 'ball_drop', ('((s.1 + s.2', '(((if s.1 == 1000003 then 7 else s.1) + s.2'))
    var('wrong_echo_wrap', 'echo_count', ('s.2 + 1)', '(s.2 + 1) % 5)'))
    var('wrong_pond_rain', 'pond_days', ('/ 8 + rain)', '/ 8 + rain % (2 ^ 32 - 1))'))
    var('wrong_scarf_test', 'scarf_rows', ('def done (r : Nat) : Bool := r % 2 == 1', 'def done (r : Nat) : Bool := (r % 2 == 1 && r != 1)'))
    var('empty_coins', 'ctl_coins', ('stops price.toNat 3 paid.toNat', 'stops price.toNat 3 paid.toNat && decide (paid.toNat ≥ 2 ^ 32)'), ('theorem witness : ∃ i, contract.pre i = true := ⟨⟨[1, 9], []⟩, by decide⟩\n', ''))
# controls inside the trigger: a recursive premise, a loop, and a size that sets how long the proof without rounds takes
S = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else E   # halvings comes from the pull request
t = (S / 'contracts/halvings.lean').read_text()
for n in (6, 9, 12, 15, 18, 21, 24, 27):
    k = f'halv{n}'
    u = t.replace('small 6 x.toNat', f'small {n} x.toNat').replace('o.ret.toNat ≤ 6', f'o.ret.toNat ≤ {n}').replace('namespace halvings', f'namespace {k}').replace('end halvings', f'end {k}')
    put(k, u, json.loads((S / 'contracts/halvings.json').read_text()), S / 'elf/halvings.elf')
t = (E / 'contracts/count_byte.lean').read_text()
for n in (8, 12, 16, 20, 24, 28):
    k = f'count{n}'
    u = t.replace('n.toNat ≤ 8', f'down 2 && n.toNat ≤ {n}').replace('def pre ', 'def down : Nat → Bool\n  | 0 => true\n  | n + 1 => down n\ndef pre ').replace('namespace count_byte', f'namespace {k}').replace('end count_byte', f'end {k}')
    put(k, u, json.loads((E / 'contracts/count_byte.json').read_text()), E / 'elf/count_byte.elf')

# examples of the repository with a recursive clause that says nothing new: times without rounds are known
for of in ('spread_bytes', 'tier_small', 'tier_staged', 'layer_weight', 'note_bytes', 'wipe_front', 'relay_bytes'):
    k = f'rec_{of}'; u = (E / f'contracts/{of}.lean').read_text()
    u = u.replace('def contract : Contract := ⟨pre, post⟩', 'def down : Nat → Bool\n  | 0 => true\n  | n + 1 => down n\ndef preR (i : In) : Bool := down 2 && pre i\ndef contract : Contract := ⟨preR, post⟩').replace(f'namespace {of}', f'namespace {k}').replace(f'end {of}', f'end {k}')
    assert 'preR, post' in u; put(k, u, json.loads((E / f'contracts/{of}.json').read_text()), E / f'elf/{of}.elf')
for n in (16, 20, 24, 28, 32, 48, 64, 76):
    k = f'widen{n}'; elf(k); u = (E / 'contracts/spread_bytes.lean').read_text()
    u = u.replace('len.toNat ≤ 12', f'len.toNat ≤ {n}').replace('def contract : Contract := ⟨pre, post⟩', 'def down : Nat → Bool\n  | 0 => true\n  | n + 1 => down n\ndef preR (i : In) : Bool := down 2 && pre i\ndef contract : Contract := ⟨preR, post⟩').replace('namespace spread_bytes', f'namespace {k}').replace('end spread_bytes', f'end {k}')
    assert f'≤ {n}' in u; put(k, u, json.loads((E / 'contracts/spread_bytes.json').read_text()), X / f'elf/{k}.elf')
