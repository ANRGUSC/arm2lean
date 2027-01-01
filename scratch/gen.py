import json, pathlib, subprocess as sp
R = pathlib.Path(__file__).resolve().parents[1]; X = R / 'scratch/ex'
K = {'r': {'kind': 'region', 'mode': 'inout'}, 'i': {'kind': 'region', 'mode': 'in'}, 'u32': {'kind': 'u32'}}
L = lambda v, n: f'{v}.length == {n}.toNat && {n}.toNat ≤ 700'
aw = "[n, m], [c], [c'] => (if m.toNat > 2 then c' == c && o.ret.toNat == 90 else if m.toNat == 2 then c' == c && o.ret.toNat == 41 else c' == List.replicate n.toNat (if m.toNat == 0 then %s else 0x6b) && o.ret.toNat == m.toNat + 17)"
st = "[n, m], [_, f], [t', f'] => f' == f && (if m.toNat == 5 then t' == f.map (· ^^^ 0x3c) && o.ret.toNat == 1 else if m.toNat == 8 then t' == f.map (· &&& %s) && o.ret.toNat == 2 else o.ret.toNat == 3)"
bo = "[n, m], _, [l', r'] => l' == List.replicate n.toNat 0x11 && r' == List.replicate m.toNat 0xc4 && o.ret.toNat == (if n.toNat < m.toNat then 6 else if n.toNat %s m.toNat then 7 else 8)"
tu = "[p, s], _, _ => o.ret.toNat == p.toNat * (if s.toNat == 0 then 3 else if s.toNat == 1 then 7 else %s)"
po = "[a, b], _, _ => o.ret.toNat == (if a.toNat > 900 then (b ^^^ 21).toNat %% 4294967296 else if b.toNat > 77 then a.toNat + 4 else if a.toNat == b.toNat then %s else a.toNat + b.toNat)"
A = ('awning', 'r u32 u32', '[n, _], [c] => ' + L('c', 'n'), '[2, 1], [[1,1]]')
S = ('stencil', 'r i u32 u32', '[n, _], [t, f] => ' + L('t', 'n') + ' && f.length == n.toNat', '[2, 5], [[1,1],[2,3]]')
B = ('border', 'r u32 r u32', '[n, m], [l, r] => ' + L('l', 'n') + ' && ' + L('r', 'm'), '[2, 1], [[1,1],[2]]')
T = ('turnstile', 'u32 u32', '[p, _], [] => p.toNat < 100000', '[2, 1], []')
Q = ('porch', 'u32 u32', '[_, _], [] => true', '[2, 1], []')
C = {'awning': (A, aw % '0x2e', 'proved'), 'awning_bad': (A, aw % '0x2f', 'refused'), 'stencil': (S, st % '0xd7', 'proved'), 'stencil_bad': (S, st % '0xd6', 'refused'),
     'border': (B, bo % '==', 'proved'), 'border_bad': (B, bo % '≤', 'proved'), 'turnstile': (T, tu % '12', 'proved'), 'turnstile_bad': (T, tu % '13', 'refused'), 'porch': (Q, po % '1', 'proved')}
# n < m, else n <= m is the same as n = m: that one is correct in other words; the wrong one swaps the remarks
C['border_same'] = C.pop('border_bad')
C['border_bad'] = (B, (bo % '==').replace('then 7 else 8', 'then 8 else 7'), 'refused')
# wrong at one rare input only, so that no search finds it and the prover itself has to refuse
C['awning_rare'] = (A, '[n, m], _, _ => o.ret.toNat == (if m.toNat > 2 then 90 else if m.toNat == 2 then 41 else if n.toNat == 613 then 5 else m.toNat + 17)', 'refused')
C['turnstile_rare'] = (T, '[p, s], _, _ => o.ret.toNat == p.toNat * (if s.toNat == 0 then 3 else if s.toNat == 1 then 7 else 12) + (if p.toNat == 77123 then 1 else 0)', 'refused')
for n, ((e, ps, pre, w), post, want) in C.items():
    sc, rg = json.loads('[' + w + ']')
    (X / f'{n}.json').write_text(json.dumps({'params': [K[p] for p in ps.split()], 'returns': 'u32'}))
    (X / f'{n}.wit').write_text(json.dumps({'scalars': sc, 'regions': [bytes(x).hex() for x in rg]}))
    (X / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {post}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{w}⟩, by decide⟩
end {n}
''')
old = [l for l in (X / 'old.txt').read_text().split('\n') if l]
(R / 'scratch/cases.txt').write_text(''.join(f'{n} {c[0][0]} {c[2]}\n' for n, c in C.items()) + '\n'.join(old) + '\n')
o = X / 'own.o'
sp.run(['/usr/bin/clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-fdata-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', R / 'scratch/own.c', '-o', o], check=True)
for e in {c[0][0] for c in C.values()}:
    sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', R / 'bench/image.ld', '-e', e, '-u', e, o, '-o', X / f'{e}.elf'], check=True)
o.unlink()
