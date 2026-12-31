"""Reviewer's own attack functions for the block rule (not for merging). Writes C, contracts, signatures; builds the ELFs."""
import pathlib, subprocess as sp
D = pathlib.Path(__file__).resolve().parent; ROOT = D.parents[1]
def tab(name, ty, v, q='const'):
    sec = '.rodata.' if q else '.data.'
    return f'static {q} {ty} {name}[{len(v)}] __attribute__((section("{sec}{name}"))) = {{{",".join(map(str, v))}}};\n'
# one table of halfwords at a 13-bit index
hump = lambda i: (i * (8191 - i)) // 257 % 65521
# spans (start, length) with class: made from an arithmetic progression, 17-bit input
spans = [(k * k * 9 + 5, k % 23 + 1) for k in range(1, 119)]
def cls(c):
    return 3 if any(s <= c < s + l for s, l in spans) else 1
P = [tuple(cls(b * 128 + l) for l in range(128)) for b in range(1024)]
U = sorted(set(P)); stage1 = [U.index(p) * 2 for p in P]; stage2 = [x for p in U for x in p]
# two stages where one stretch points outside the second table; that table is the last thing in the image
r1 = [(b * 7) % 40 for b in range(512)]; r1[300] = 200
lf = [(p * 3 + l) % 251 for p in range(40) for l in range(32)]
C = '#include <stdint.h>\n' + tab('hump_tab', 'uint16_t', [hump(i) for i in range(8192)]) \
  + tab('sq', 'uint8_t', [i % 199 for i in range(16384)]) \
  + tab('spn_a', 'uint16_t', stage1) + tab('spn_b', 'uint8_t', stage2) \
  + tab('out_a', 'uint8_t', r1) + tab('out_b', 'uint8_t', lf) \
  + tab('rw', 'uint8_t', [i % 199 for i in range(16384)], '') + '''
uint32_t hump(uint32_t x) { return x < 8192 ? hump_tab[x] : 65535; }
/* index 1 .. 16384 of a table of 16384 entries: past the end for one input */
uint32_t past(uint32_t x) { return sq[(x & 16383) + 1]; }
uint32_t spn(uint32_t x) { return x >> 17 ? 1 : spn_b[spn_a[x >> 7] * 64 + (x & 127)]; }
/* stretch 300 picks piece 200 of 40: outside the image */
uint32_t outside(uint32_t x) { return x >> 14 ? 9 : out_b[out_a[x >> 5] * 32 + (x & 31)]; }
/* the table can be written: its start values are not known at entry */
uint32_t writable(uint32_t x) { return x < 16384 ? ((volatile uint8_t *)rw)[x] : 0; }
/* two input words in one index */
uint32_t twoword(uint32_t x, uint32_t y) { return sq[(x & 127) * 128 + (y & 127)]; }
/* an index that is not affine in the low bits */
uint32_t bent(uint32_t x) { x &= 16383; return sq[x ^ (x >> 7)]; }
'''
(D / 'a.c').write_text(C)
def con(name, defs, body, args=('x',), w='[77]'):
    pat = ', '.join(args); und = ', '.join('_' for _ in args)
    return f'''import CC2Lean
open CC2Lean
namespace {name}
{defs}
def pre (i : In) : Bool := match i.scalars, i.regions with
  | [{und}], [] => true
  | _, _ => false
def post (i : In) (o : Out) : Bool := match i.scalars, i.regions with
  | [{pat}], [] => {body}
  | _, _ => false
def contract : Contract := ⟨pre, post⟩
theorem witness : ∃ i, contract.pre i = true := ⟨⟨{w}, []⟩, by decide⟩
end {name}
'''
eq = lambda e: f'o.ret.toNat == {e}'
H = 'def f (x : Nat) : Nat := if x < 8192 then x * (8191 - x) / 257 % 65521 else 65535'
def S(sp_): return ('def spans : List (Nat × Nat) := [' + ', '.join(f'({s}, {l})' for s, l in sp_) + ']\n'
    'def f (x : Nat) : Nat := if spans.any (fun s => s.1 ≤ x && x < s.1 + s.2) then 3 else 1')
w1 = list(spans); w1[70] = (spans[70][0], spans[70][1] + 1)            # one value too many
w2 = spans + [(2 ** 32 - 1, 1)]                                          # wrong for the last input only
w3 = spans + [(131072, 1)]                                               # wrong for the first input past the tables
OUT = 'def f (x : Nat) : Nat := if x < 16384 then (x / 32 * 7 % 40 * 3 + x % 32) % 251 else 9'
cases = {  # case: (elf symbol, wanted, contract)
 'hump_ok': ('hump', 'proved', con('hump_ok', H, eq('f x.toNat'))),
 'hump_bad': ('hump', 'open', con('hump_bad', H.replace(':= if', ':= if x = 5003 then 7 else if'), eq('f x.toNat'))),
 'past_all': ('past', 'open', con('past_all', '', eq('(x.toNat % 16384 + 1) % 199'))),
 'past_free': ('past', 'open', con('past_free', '', 'x.toNat % 16384 == 16383 || (' + eq('(x.toNat % 16384 + 1) % 199') + ')')),
 'spn_ok': ('spn', 'proved', con('spn_ok', S(spans), eq('f x.toNat'))),
 'spn_one': ('spn', 'open', con('spn_one', S(w1), eq('f x.toNat'))),
 'spn_last': ('spn', 'open', con('spn_last', S(w2), eq('f x.toNat'))),
 'spn_edge': ('spn', 'open', con('spn_edge', S(w3), eq('f x.toNat'))),
 'outside_free': ('outside', 'open', con('outside_free', OUT, 'x.toNat / 32 == 300 || (' + eq('f x.toNat') + ')')),
 'writable': ('writable', 'open', con('writable', '', eq('(if x.toNat < 16384 then x.toNat % 199 else 0)'))),
 'twoword': ('twoword', 'any', con('twoword', '', eq('(x.toNat % 128 * 128 + y.toNat % 128) % 199'), ('x', 'y'), '[7, 7]')),
 'bent': ('bent', 'any', con('bent', '', eq('(x.toNat % 16384 ^^^ (x.toNat % 16384 / 128)) % 199'))),
}
if __name__ == '__main__':
    o = D / 'a.o'
    sp.run(['clang', '-Os', '-ffreestanding', '-fno-builtin', '-ffunction-sections', '-mgeneral-regs-only', '--target=aarch64-unknown-none-elf', '-c', D / 'a.c', '-o', o], check=True)
    for e in sorted({c[0] for c in cases.values()}):
        sp.run(['ld.lld', '-static', '--gc-sections', '--build-id=none', '-z', 'max-page-size=4096', '-T', ROOT / 'bench/image.ld', '-e', e, '-u', e, o, '-o', D / f'{e}.elf'], check=True)
    o.unlink()
    for n, (e, want, text) in cases.items():
        (D / f'{n}.lean').write_text(text)
        np = 2 if e == 'twoword' else 1
        (D / f'{n}.json').write_text('{"params": [' + ', '.join(['{"kind": "u32"}'] * np) + '], "returns": "u32"}\n')
    (D / 'cases.txt').write_text(''.join(f'{n} {c[0]} {c[1]}\n' for n, c in cases.items()))
    print(len(U), len(stage2), len(spans), spans[-1])
