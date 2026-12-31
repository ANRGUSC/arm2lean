import json, pathlib, subprocess as sp
R = pathlib.Path(__file__).resolve().parents[1]; X = R / 'scratch/ex'
RG = {'kind': 'region', 'mode': 'inout'}; IN = {'kind': 'region', 'mode': 'in'}
def k(x): return {'r': RG, 'i': IN}.get(x) or {'kind': x}
ROW = 'row.length == n.toNat && n.toNat ≤ 500'
# name: elf, params, return, pre arm, post arm (scalars, regions before, regions after), witness, wanted
C = {
 'k_fixed': ('k_fixed', 'r r u32', 'u32', '[n], [a, row] => a.length == 1 && '+ROW, '[n], _, [a\', row\'] => a\' == [9] && row\' == List.replicate n.toNat 7 && o.ret.toNat == TONE', '[2], [[4],[1,1]]', 'proved'),
 'k_few': ('k_few', 'r r u32 u8', 'u32', '[n, s], [a, row] => a == [255] && 243 ≤ s.toNat && s.toNat < 255 && '+ROW, '[n, s], _, [a\', row\'] => a\' == [s.setWidth 8] && row\' == List.replicate n.toNat 7 && o.ret.toNat == (255 - s.toNat) % 2', '[2, 250], [[255],[1,1]]', 'proved'),
 'k_side': ('k_side', 'r u8', 'u32', '[s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255', '[s], _, [a\'] => a\' == [s.setWidth 8] && o.ret.toNat == (255 - s.toNat) % 2', '[250], [[255]]', 'proved'),
 'k_side_start': ('k_side_start', 'r u8', 'u32', '[s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255', '[s], _, [a\'] => a\' == [s.setWidth 8] && o.ret.toNat == (255 - s.toNat) % 2', '[250], [[255]]', 'proved'),
 'k_reg': ('k_reg', 'u32', 'u32', '[n], [] => n.toNat < 1000000', '[n], _, _ => o.ret.toNat == 3 * n.toNat', '[5], []', 'proved'),
 'k_back': ('k_back', 'r i u32', None, '[n], [t, f] => t.length == n.toNat && f.length == n.toNat && n.toNat ≤ 12', '[n], [_, f], [t\', f\'] => t\' == f.map (· ^^^ 0x55) && f\' == f', '[2], [[1,1],[2,3]]', 'proved'),
 'k_open': ('k_open', 'r u8', 'u32', '[s], [[a]] => a.toNat ≤ s.toNat && s.toNat ≤ a.toNat + 12', '[s], [[a]], [a\'] => a\' == [s.setWidth 8] && o.ret.toNat == 2 * (s.toNat - a.toNat)', '[7], [[4]]', 'proved'),
 'k_excl': ('k_excl', 'r u32', 'u32', '[f], [a] => a == [0,0,0,0] && 0 < f.toNat && f.toNat ≤ 12', '[f], _, _ => o.ret.toNat == 5 * f.toNat', '[3], [[0,0,0,0]]', 'proved'),
 'w_grow_ok': ('w_grow', 'r u8', 'u64', '[s], [a] => a == [255] && s.toNat < 255', '[s], _, _ => o.ret.toNat == 268435456 * (255 - s.toNat) % 4294967296', '[250], [[255]]', 'proved'),
 'w_grow_bad': ('w_grow', 'r u8', 'u64', '[s], [a] => a == [255] && s.toNat < 255', '[s], _, _ => o.ret.toNat == 268435456 * (255 - s.toNat)', '[250], [[255]]', 'refused'),
 'w_full_bad': ('w_full', 'r u8', 'u32', '[s], [a] => a == [255] && s.toNat < 256', '[s], _, _ => o.ret.toNat == 20 * (255 - s.toNat)', '[250], [[255]]', 'refused'),
 'w_full_one': ('w_full', 'r u8', 'u32', '[s], [a] => a == [255] && s.toNat < 255', '[s], _, _ => o.ret.toNat == (if s.toNat = 3 then 20 else 20 * (255 - s.toNat))', '[250], [[255]]', 'refused'),
 'm_end_bad': ('m_end', 'r u8', 'u32', '[s], [a] => a == [255] && 235 ≤ s.toNat && s.toNat < 255', '[s], _, [a\'] => a\' == [o.ret.setWidth 8]', '[253], [[255]]', 'refused'),
 'm_end_ok': ('m_end', 'r u8', 'u32', '[s], [a] => a == [255] && (s == 253 || s == 243)', '[s], _, [a\'] => a\' == [o.ret.setWidth 8]', '[253], [[255]]', 'proved'),
 'w_other_bad': ('w_other', 'r r u8', 'u32', '[s], [a, b] => a == [255] && b == [255] && s.toNat < 255', '[s], _, _ => o.ret.toNat == 255 - s.toNat', '[250], [[255],[255]]', 'refused'),
 'w_hit_bad': ('w_hit', 'r u32 u8', 'u32', '[k, s], [a] => a == [1,2,255,4] && k.toNat < 4 && 10 ≤ s.toNat && s.toNat < 255', '[_, s], _, _ => o.ret.toNat == 255 - s.toNat', '[0, 250], [[1,2,255,4]]', 'refused'),
 'g_few': ('g_few', 'r r u32 u8', 'u32', '[n, s], [a, row] => a == [255] && 243 ≤ s.toNat && s.toNat < 255 && '+ROW, '[n, s], _, [a\', row\'] => a\' == [s.setWidth 8] && row\' == List.replicate n.toNat 7 && o.ret.toNat == (255 - s.toNat) ^^^ ((255 - s.toNat) / 2)', '[2, 250], [[255],[1,1]]', 'proved'),
 'g_long': ('g_long', 'r u8', 'u32', '[s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255', '[s], _, _ => o.ret.toNat == (255 - s.toNat) ^^^ ((255 - s.toNat) / 2)', '[250], [[255]]', 'proved'),
 'g_long_start': ('g_long_start', 'r u8', 'u32', '[s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255', '[s], _, _ => o.ret.toNat == (255 - s.toNat) ^^^ ((255 - s.toNat) / 2)', '[250], [[255]]', 'proved'),
 'e_add': ('e_add', 'u32', 'u32', '[f], [] => 0 < f.toNat && f.toNat ≤ 12', '[f], _, _ => o.ret.toNat == 5 * f.toNat', '[3], []', 'proved'),
 'e_mark': ('e_mark', 'r u8', 'u32', '[s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255', '[s], _, _ => o.ret.toNat == 5 * (255 - s.toNat)', '[250], [[255]]', 'proved'),
 'k_open_few': ('k_open', 'r u8', 'u32', '[s], [[a]] => 3 ≤ a.toNat && a.toNat ≤ 4 && 5 ≤ s.toNat && s.toNat ≤ 9', '[s], [[a]], [a\'] => a\' == [s.setWidth 8] && o.ret.toNat == 2 * (s.toNat - a.toNat)', '[7], [[4]]', 'proved'),
}
for op, f in {'cube': 'K * K * K', 'hash': '(K * 2654435761 % 4294967296) / 134217728', 'part': '5040 / K', 'turn': '(K * K + 7) % 11', 'quot': 'K', 'comb': 's.toNat', 'pick': 'K'}.items():
    f = f.replace('K', '(255 - s.toNat)')
    C[f'{op}_few'] = (f'{op}_few', 'r r u32 u8', 'u32', '[n, s], [a, row] => a == [255] && 243 ≤ s.toNat && s.toNat < 255 && '+ROW, f'[n, s], _, [a\', row\'] => a\' == [s.setWidth 8] && row\' == List.replicate n.toNat 7 && o.ret.toNat == {f}', '[2, 250], [[255],[1,1]]', 'proved')
    for v in ('long', 'start'):
        C[f'{op}_{v}'] = (f'{op}_{v}', 'r u8', 'u32', '[s], [a] => a == [255] && 170 ≤ s.toNat && s.toNat < 255', f'[s], _, _ => o.ret.toNat == {f}', '[250], [[255]]', 'proved')
for op, f in {'quot': 'K', 'comb': 's.toNat'}.items():
    e, a, b, pre, post, w, x = C[f'{op}_few']
    C[f'{op}_mid'] = (e, a, b, pre.replace('243', '195'), post, w, x)
e, a, b, pre, post, w, x = C['quot_few']
C['quot_wide'] = (e, a, b, pre.replace('243', '170'), post, w, x)
C['quot_late'] = ('late', a, b, pre.replace('243', '170'), post, w, x)
import re
def wit(w):
    a, b = w.split('], [', 1) if '], [' in w else (w, ']')
    sc = json.loads('[' + a.strip('[] ') + ']'); rg = json.loads('[' + b) if b != ']' else []
    return json.dumps({'scalars': sc, 'regions': [bytes(x).hex() for x in rg]})
t = 1
for _ in range(9): t = (t * 5 ^ 3) % 2**32
X.mkdir(exist_ok=True)
for n, (e, ps, ret, pre, post, wit_, want) in C.items():
    sig = {'params': [k(p) for p in ps.split()]}
    sig['returns'] = ret or 'void'
    (X / f'{n}.json').write_text(json.dumps(sig))
    (X / f'{n}.wit').write_text(wit(wit_))
    (X / f'{n}.lean').write_text(f'''import CC2Lean
open CC2Lean
namespace {n}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | {pre}
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions, o.regions with
  | {post.replace('TONE', str(t))}
  | _, _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{wit_}⟩, by decide⟩
end {n}
''')
(R / 'scratch/cases.txt').write_text(''.join(f'{n} {c[0]} {c[6]}\n' for n, c in C.items()))
o = X / 'own.o'
sp.run(['/usr/bin/clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-fdata-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', R / 'scratch/own.c', '-o', o], check=True)
for e in {c[0] for c in C.values()}:
    sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', R / 'bench/image.ld', '-e', e, '-u', e, o, '-o', X / f'{e}.elf'], check=True)
o.unlink()
