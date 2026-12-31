"""Second round (scratch): the wide cases with the argument read as it is, the examples with one byte changed, and the wide cases of the
review of pull request 6 (copied unchanged)."""
import pathlib, shutil, sys
O = pathlib.Path(__file__).resolve().parent; EX = O / 'ex'; E = O.parent / 'examples/functions'; R = pathlib.Path('/home/claude/wt/review-a64-6/scratch/rv')
import re
lines = []
def put(n, elf, sig, text, want):
    (EX / f'{n}.json').write_text(sig); (EX / f'{n}.lean').write_text(text); lines.append(f'{n} {elf} {want}\n')
one = '{"params": [{"kind": "u32"}], "returns": "u32"}\n'
for n in ['w_two', 'w_long', 'w_entry', 'w_out_free', 'w_longbad', 'w_range', 'w_off_free', 'w_rw']:
    t = (EX / f'{n}.lean').read_text().replace(n, n + '2').replace('let x := (sx.truncate 32).toNat; ', '').replace('[sx]', '[s]')
    a, b = t.split('  | [s], [] => '); body, rest = b.split('\n', 1); t = a + '  | [s], [] => ' + re.sub(r'\bx\b', 's.toNat', body) + '\n' + rest
    e, w = next(l.split()[1:] for l in (O / 'cases.txt').read_text().splitlines() if l.startswith(n + ' ')); put(n + '2', e, one, t, w)
def mutate(ex, new, off_from_table_end, want):
    """The example with one table byte changed: the last byte of the image minus an offset."""
    from elftools.elf.elffile import ELFFile
    d = bytearray((E / f'elf/{ex}.elf').read_bytes()); s = ELFFile(open(E / f'elf/{ex}.elf', 'rb')).get_section_by_name('.rodata')
    p = s['sh_offset'] + s['sh_size'] - 1 - off_from_table_end; d[p] ^= 1; (EX / f'{new}.elf').write_bytes(d); print(new, 'file byte', p, 'of', s['sh_size'])
    put(new, new, (E / f'contracts/{ex}.json').read_text(), (E / f'contracts/{ex}.lean').read_text().replace(ex, new), want)
mutate('shade_of', 'shade_mut', 0, 'open'); mutate('shade_of', 'shade_mut2', 5003, 'open')
t = (E / 'contracts/shade_of.lean').read_text()
put('shade_range', 'shade_copy', one, t.replace('shade_of', 'shade_range').replace('< 16384', '< 16385'), 'open'); shutil.copy(E / 'elf/shade_of.elf', EX / 'shade_copy.elf')
for l in (R / 'cases.txt').read_text().splitlines():
    n, e, w = l.split()
    if n in ('hump_ok', 'hump_bad', 'past_all', 'past_free', 'spn_ok', 'spn_one', 'outside_free', 'inside_ok', 'near_bad', 'writable'):
        shutil.copy(R / f'{e}.elf', EX / f'{e}.elf'); put(n, e, (R / f'{n}.json').read_text(), (R / f'{n}.lean').read_text(), w)
old = [l + '\n' for l in (O / 'cases.txt').read_text().splitlines()]
(O / 'cases.txt').write_text(''.join(l for l in old if l not in lines) + ''.join(lines))
