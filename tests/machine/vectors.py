#!/usr/bin/env python3
"""Compare the model with Unicorn on random cases of every form in the frozen profile, and the decoder with the profile.

    lake build a64vec && python3 tests/machine/vectors.py [--write]

Scorecard measure 1: a form counts as validated with at least 64 cases that agree, and without a disagreement. Each case has random registers
and flags with edge values, and one instruction (store-exclusives also have the one before them). Every case checks the kind of end. Normal completion also checks
X0 to X30, SP, PC, NZCV and the whole data page. Access faults check only the kind of end. SVC and BRK also check X0 to X30, SP and NZCV,
and compare the immediate with the instruction word, skipping PC and memory. All three kinds of comparison count toward the minimum. The rules for words that must be refused are written here again, not taken from the model.
--write stores the counts in evidence/instruction-coverage.json; without it they are compared with that file."""
import collections, json, pathlib, random, subprocess as sp, sys
from unicorn import *
from unicorn.arm64_const import *

ROOT = pathlib.Path(__file__).resolve().parents[2]
FORMS = json.loads((ROOT / 'tests/machine/a64-base-integer.json').read_text())['forms']
OUT = ROOT / 'evidence/instruction-coverage.json'
CODE, DATA, PAGE, M64 = 0x400000, 0x402000, 0x1000, 2**64 - 1
CASES = 80
REGS = [UC_ARM64_REG_X0 + i for i in range(29)] + [UC_ARM64_REG_X29, UC_ARM64_REG_X30, UC_ARM64_REG_SP]
EDGE = [0, 1, 2, 31, 32, 63, 64, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff, 2**31 - 1, 2**31, 2**32 - 1, 2**32, 2**63 - 1, 2**63, M64, M64 - 1, 0xffffffff80000000]
R = random.Random('arm2lean-a64-vectors-1')
CLREX = 0xd503305f

pats = [(int(e['mask'], 16), int(e['match'], 16), f['id'], [(int(x['mask'], 16), int(x['match'], 16)) for x in f.get('except') or []])
        for f in FORMS for e in f['encoding']]
pats.sort(key=lambda p: -bin(p[0]).count('1'))
junk = bytes((a * 73 + a // 256 * 151 + 41) & 255 for a in range(DATA, DATA + PAGE))
fld = lambda w, lo, n: w >> lo & (1 << n) - 1


def owner(w):
    for m, v, i, ex in pats:
        if w & m == v and not any(w & a == b for a, b in ex):
            return i


def refused(i, w):
    """Words of a form that are UNDEFINED, reserved or CONSTRAINED UNPREDICTABLE."""
    rt, rn, rt2, rs, sf = fld(w, 0, 5), fld(w, 5, 5), fld(w, 10, 5), fld(w, 16, 5), w >> 31
    ds, name = 64 if sf else 32, i.split('_')[0]
    if '_imm_' in i and name in ('AND', 'ORR', 'EOR', 'ANDS'):
        n, s = fld(w, 22, 1), fld(w, 10, 6)
        x = n << 6 | s ^ 63
        if n and not sf or x < 2: return True
        e = 1 << x.bit_length() - 1
        return s % e == e - 1
    if name in ('MOVN', 'MOVZ', 'MOVK'): return not sf and fld(w, 21, 2) > 1
    if name in ('SBFM', 'BFM', 'UBFM'): return fld(w, 22, 1) != sf or fld(w, 16, 6) >= ds or fld(w, 10, 6) >= ds
    if name == 'EXTR': return fld(w, 22, 1) != sf or fld(w, 10, 6) >= ds
    if '_shift_' in i: return fld(w, 10, 6) >= ds or (name[:3] in ('ADD', 'SUB') and fld(w, 22, 2) == 3)
    if '_ext_' in i: return fld(w, 10, 3) > 4
    if name.startswith(('LDP', 'STP', 'LDNP', 'STNP')):
        wb = i.split('_')[1] in ('pre', 'post')
        return name[0] == 'L' and rt == rt2 or wb and rn != 31 and rn in (rt, rt2)
    if i.split('_')[-1] in ('pre', 'post') or '_pre_' in i or '_post_' in i: return rn == rt and rn != 31
    if '_reg' in i and name.startswith(('LDR', 'STR', 'PRFM')): return fld(w, 13, 3) & 2 == 0
    if name.startswith(('STXP', 'STLXP')): return rs in (rt, rt2) or rs == rn != 31
    if name.startswith(('STXR', 'STLXR')): return rs == rt or rs == rn != 31
    if name.startswith(('LDXP', 'LDAXP')): return rt == rt2
    return False


def value():
    k = R.random()
    return R.choice(EDGE) if k < .4 else R.getrandbits(64) if k < .8 else R.getrandbits(R.randrange(1, 64))


def sx(v, n): return v - (1 << n) if v >> n - 1 else v


def case(i, enc):
    """A word of the form, registers and flags. None if the draw doesn't suit."""
    m, v = enc
    w = v | R.getrandbits(32) & ~m & 0xffffffff
    if owner(w) != i or refused(i, w): return
    rs = [value() for _ in range(32)]
    rs[31] = DATA + 16 * R.randrange(16, 240)
    words, rn, name = [w], fld(w, 5, 5), i.split('_')[0]
    if name in ('BR', 'BLR', 'RET') and rn != 31: rs[rn] = R.getrandbits(47) & ~3
    mem = fld(w, 27, 1) == 1 and fld(w, 25, 1) == 0
    lit = '_lit' in i
    if lit:
        w = words[0] = w & ~(0x7ffff << 5) | (DATA - CODE) // 4 + R.randrange(PAGE // 4 - 1) << 5
    if mem and not lit:
        ex = fld(w, 24, 6) == 8
        pairs = fld(w, 27, 3) == 5 or ex and name.startswith(('LDXP', 'LDAXP', 'STXP', 'STLXP'))
        size = 4 << fld(w, 31, 1) if fld(w, 27, 3) == 5 else 1 << fld(w, 30, 2)
        n = size * (2 if pairs else 1)
        if rn != 31 or not ex:
            if ex: off = 0
            elif fld(w, 27, 3) == 5: off = 0 if '_post' in i else sx(fld(w, 15, 7), 7) * size
            elif fld(w, 24, 1): off = fld(w, 10, 12) * size
            elif fld(w, 21, 1):
                rm, o = fld(w, 16, 5), fld(w, 13, 3)
                if rm == rn: return
                if rm != 31: rs[rm] = R.getrandbits(64) if R.random() < .6 else R.getrandbits(8)
                x = 0 if rm == 31 else rs[rm]
                x = {2: x & 0xffffffff, 3: x, 6: sx(x & 0xffffffff, 32), 7: x}[o]
                off = x << (size.bit_length() - 1 if fld(w, 12, 1) else 0)
            else: off = 0 if '_post' in i else sx(fld(w, 12, 9), 9)
            k = R.random()
            # Mostly inside the page, some at its edges, across them, or in the code page. SP stays a multiple of 16.
            a = DATA + (R.randrange(PAGE - n + 1) if k < .85 else R.choice([0, PAGE - n, PAGE - n + 1, -1, PAGE, 1 - n, CODE - DATA]))
            if ex: a -= a % n
            if rn == 31:
                a = DATA + R.randrange(PAGE - n + 1) if not pairs else a
                if (a - off) % 16: a -= (a - off) % 16
            rs[rn] = a - off & M64
        if name.startswith(('STX', 'STLX')):
            q = fld(w, 21, 1)
            load = w & ~(31 << 16) | 31 << 16 | 1 << 22
            if R.random() < .7:
                # A load-exclusive of the same bytes into registers that the store doesn't use as its base.
                free = [r for r in range(31) if r != rn]
                a, b = R.sample(free, 2)
                words = [load & ~31 & ~(31 << 10) | a | (b if q else 31) << 10, w]
            else: words = [CLREX, w]
    return words, rs, R.getrandbits(4)


class Emu:
    def __init__(self):
        u = self.u = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
        u.ctl_set_cpu_model(UC_CPU_ARM64_A72)
        u.mem_map(CODE, PAGE, UC_PROT_READ | UC_PROT_EXEC)
        u.mem_map(DATA, PAGE, UC_PROT_READ | UC_PROT_WRITE)
        u.hook_add(UC_HOOK_INTR, self.intr)

    def intr(self, u, no, _):
        self.no = no
        u.emu_stop()

    def run(self, words, rs, f):
        u, self.no = self.u, None
        u.mem_write(CODE, b''.join(w.to_bytes(4, 'little') for w in words) + bytes(16))
        u.ctl_remove_cache(CODE, CODE + 32)
        u.mem_write(DATA, junk)
        for k, v in zip(REGS, rs): u.reg_write(k, v)
        u.reg_write(UC_ARM64_REG_NZCV, f << 28)
        pc = CODE
        try:
            for _ in words:
                try: u.emu_start(pc, 0, count=1)
                except UcError as e:
                    # Unicorn looks at the target of a branch before it stops. The branch itself is done then.
                    if e.errno not in (UC_ERR_FETCH_UNMAPPED, UC_ERR_FETCH_PROT): raise
                if self.no is not None: break
                pc = u.reg_read(UC_ARM64_REG_PC)
            r = 'next' if self.no is None else {2: 'svc', 7: 'brk'}.get(self.no, f'intr{self.no}')
        except UcError as e:
            r = 'access' if e.errno in (UC_ERR_READ_UNMAPPED, UC_ERR_WRITE_UNMAPPED, UC_ERR_WRITE_PROT) else f'error{e.errno}'
        mem = u.mem_read(DATA, PAGE)
        return r, pc, [u.reg_read(k) for k in REGS], u.reg_read(UC_ARM64_REG_NZCV) >> 28, \
            ','.join(f'{k:04x}{b:02x}' for k, b in enumerate(mem) if b != junk[k])


def lean(mode, lines):
    r = sp.run([ROOT / '.lake/build/bin/a64vec', mode], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True)
    out = r.stdout.splitlines()
    assert len(out) == len(lines), (len(out), len(lines))
    return out


def main():
    emu, todo = Emu(), []
    for f in FORMS:
        n = 0
        for _ in range(100000):
            if n == CASES: break
            e = R.choice(f['encoding'])
            c = case(f['id'], (int(e['mask'], 16), int(e['match'], 16)))
            if c: todo.append((f['id'], *c)); n += 1
    out = lean('run', [f"{','.join(f'{w:x}' for w in ws)} {','.join(f'{r:x}' for r in rs)} {f:x}" for _, ws, rs, f in todo])
    good, bad, ends = collections.Counter(), collections.defaultdict(list), collections.Counter()
    for (i, ws, rs, f), l in zip(todo, out):
        r, pc, regs, nz, mem = l.split(' ')
        e = emu.run(ws, rs, f)
        ends[e[0]] += 1
        kind = r.rstrip('0123456789')
        # No emulator reports the immediate of SVC and BRK: compare it with the word.
        same = kind == e[0] and (kind not in ('svc', 'brk') or int(r[3:]) == fld(ws[-1], 5, 16))
        # After an access fault only the kind counts: the architecture leaves a partly done pair open.
        if same and kind == 'next':
            same = (int(pc, 16), [int(x, 16) for x in regs.split(',')], int(nz), mem) == e[1:]
        elif same and kind in ('svc', 'brk'):
            same = [int(x, 16) for x in regs.split(',')] == e[2] and int(nz) == e[3]
        if same: good[i] += 1
        else: bad[i].append((ws, r, e[0], [(k, x, hex(y)) for k, (x, y) in enumerate(zip(regs.split(','), e[2])) if int(x, 16) != y][:3], nz, e[3], pc, hex(e[1]), mem, e[4]))
    # The decoder accepts a word exactly if a form owns it and it is not refused.
    ws = [R.getrandbits(32) for _ in range(150000)]
    for m, v, _, _ in pats: ws += [v | R.getrandbits(32) & ~m & 0xffffffff for _ in range(300)] + [v ^ 1 << k for k in range(32)]
    want = [bool((i := owner(w)) and not refused(i, w)) for w in ws]
    dec = [(hex(w), x, a) for w, x, a in zip(ws, want, lean('decode', [f'{w:x}' for w in ws])) if x != (a == '1')]
    ok = [f['id'] for f in FORMS if good[f['id']] >= 64 and not bad.get(f['id'])]
    row = {'profile': 'a64-base-integer', 'forms': len(FORMS), 'validated': len(ok), 'cases': len(todo), 'agree': sum(good.values()),
           'ends': dict(sorted(ends.items())), 'decoder_words': len(ws), 'decoder_accepted': sum(want), 'decoder_differences': len(dec),
           'reference': f'unicorn {uc_version()[0]}.{uc_version()[1]}, Cortex-A72', 'per_form': {f['id']: good[f['id']] for f in FORMS}}
    print({k: v for k, v in row.items() if k != 'per_form'})
    for i, b in [x for x in bad.items() if x[1]][:25]: print(i, len(b), 'differ, first:', b[0])
    if dec: print('decoder:', dec[:20])
    text = json.dumps(row, indent=1) + '\n'
    if '--write' in sys.argv: OUT.write_text(text)
    elif OUT.exists() and OUT.read_text() != text: sys.exit('the counts differ from ' + str(OUT))
    sys.exit(len(ok) != len(FORMS) or bool(dec))


if __name__ == '__main__':
    main()
