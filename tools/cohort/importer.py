#!/usr/bin/env python3
"""Find everything that a call of the ELF's entry point can reach, from the ELF alone.

Code is followed instruction by instruction from the entry: branches, calls, jump tables, literal pools and
address constants. Data objects named by reached code are followed through the pointers that they hold.
Addresses are built in pieces (ADRP, then ADD or the offset of a load), and one page address can serve many uses in
other blocks. So each instruction has a state: the addresses that a register may hold and an upper bound of its value.
The states grow until nothing changes.
An indirect call may go to any function whose address is taken in reached code or data, so all of those are
included. If no address is taken, such a call has no possible target in the image: it is reported as dead, and
running it would be a fault at the first fetch. Anything that cannot be settled this way raises Refused with its cause.

The instruction fields are read here by hand. The replay lets the Lean decoder read every imported instruction again."""
import bisect, collections, io, json, pathlib, struct, sys
from elftools.elf.elffile import ELFFile
from common import *


class Refused(Exception):
    def __init__(self, cause, detail):
        super().__init__(f'{cause}: {detail}')
        self.cause = cause


class Forms:
    """The frozen instruction list: which form owns a word."""
    def __init__(self):
        self.f = [(f['id'], [(int(e['mask'], 16), int(e['match'], 16)) for e in f['encoding']]) for f in json.loads(forms_file().read_text())['forms']]
        self.cache = {}

    def owner(self, w):
        if w not in self.cache:
            hits = [(bin(m).count('1'), i) for i, enc in self.f for m, v in enc if w & m == v]
            self.cache[w] = max(hits)[1] if hits else None
        return self.cache[w]


def sx(v, n):
    return v - (1 << n) if v >> (n - 1) & 1 else v


class State:
    """What is known before an instruction. `v`: per register the values it may hold, as tuples
      ('p', page) from ADRP, ('a', address), ('t', table, entry size, signed, entries or None) loaded from a table,
      ('j', base, shift, *table) target of a jump table, ('u',) some other sum.
    `ub`: per register a proved upper bound. `cmp`: the register and constant of the last CMP."""
    def __init__(self, v=None, ub=None, cmp=None):
        self.v, self.ub, self.cmp = dict(v or {}), dict(ub or {}), cmp

    def copy(self):
        return State(self.v, self.ub, self.cmp)

    def kill(self, *regs):
        for r in regs:
            self.v.pop(r, None); self.ub.pop(r, None)
            if self.cmp and self.cmp[0] == r:
                self.cmp = None

    def join(self, o):
        """Take in another way to get here. True if something is new."""
        new = False
        for r, s in o.v.items():
            if not s <= self.v.get(r, frozenset()):
                self.v[r] = self.v.get(r, frozenset()) | s; new = True
        for r, b in list(self.ub.items()):
            c = o.ub.get(r)
            if c is None:
                del self.ub[r]; new = True
            elif c > b:
                self.ub[r] = c; new = True
        if self.cmp and self.cmp != o.cmp:
            self.cmp = None; new = True
        return new


class Image:
    def __init__(self, path, symbol=None):
        """With `symbol`, the entry must be that function."""
        self.path, self.forms = pathlib.Path(path), Forms()
        self.raw = self.path.read_bytes()
        e = ELFFile(io.BytesIO(self.raw))
        if e['e_machine'] != 'EM_AARCH64' or e['e_type'] != 'ET_EXEC' or not e.little_endian or e.elfclass != 64:
            raise Refused('format', 'not a static little-endian AArch64 executable')
        self.entry = e['e_entry']
        self.segs = [(s['p_vaddr'], s['p_memsz'], s.data().ljust(s['p_memsz'], b'\0'), s['p_flags'], s['p_filesz'])
                     for s in e.iter_segments() if s['p_type'] == 'PT_LOAD' and s['p_memsz']]
        self.funcs, self.objs, self.maps, self.names, marks = {}, {}, [], {}, set()
        if e.get_section_by_name('.symtab') is None:
            raise Refused('format', 'no symbol table (stripped)')
        for s in e.get_section_by_name('.symtab').iter_symbols():
            v, t = s['st_value'], s['st_info']['type']
            if s['st_shndx'] == 'SHN_UNDEF' or v == ABSENT:
                if v == ABSENT:
                    self.names.setdefault(ABSENT, []).append(s.name)
                continue
            if s.name[:2] in ('$x', '$d'):
                self.maps.append((v, s.name[1])); continue
            if t == 'STT_FUNC':
                self.funcs[v] = max(self.funcs.get(v, 0), s['st_size']); marks.add(v)
                self.names.setdefault(v, []).append(s.name)
            elif t in ('STT_OBJECT', 'STT_NOTYPE') and s.name:
                self.objs[v] = max(self.objs.get(v, 0), s['st_size']); marks.add(v)
                self.names.setdefault(v, []).append(s.name)
        # of two mapping symbols at one address the later one wins, and '$x' sorts after '$d'
        self.maps.sort()
        self.mapk = [m[0] for m in self.maps]
        self.marks = sorted(marks | {b for a, n, *_ in self.segs for b in (a, a + n)})
        self.sections = [(s['sh_addr'], s['sh_addr'] + s['sh_size']) for s in e.iter_sections() if s['sh_flags'] & 2 and s['sh_size']]
        self.code = [(s['sh_addr'], s['sh_addr'] + s['sh_size']) for s in e.iter_sections() if s['sh_flags'] & 4 and s['sh_size']]
        # every allocated, writable section that is not empty: (address, size, thread-local)
        self.wsecs = sorted((s['sh_addr'], s['sh_size'], bool(s['sh_flags'] & 0x400)) for s in e.iter_sections()
                            if s['sh_flags'] & 3 == 3 and s['sh_size'])
        if self.entry not in self.funcs:
            raise Refused('format', 'the entry is not a function')
        if symbol and symbol not in self.names[self.entry]:
            raise Refused('missing function', f'the entry is not {symbol}')

    def name(self, a):
        return self.names.get(a, [hex(a)])[0]

    def seg(self, a):
        return next((s for s in self.segs if s[0] <= a < s[0] + s[1]), None)

    def read(self, a, n):
        s = self.seg(a)
        if not s or a + n > s[0] + s[1]:
            raise Refused('address', f'{a:#x} is outside the image')
        return s[2][a - s[0]:a - s[0] + n]

    def u64(self, a):
        return struct.unpack('<Q', self.read(a, 8))[0]

    def kind(self, a):
        if not any(s <= a < t for s, t in self.code):
            return 'd'
        i = bisect.bisect_right(self.mapk, a) - 1
        return self.maps[i][1] if i >= 0 else None

    def extent(self, a):
        """The object around `a`: its symbol's range, or the gap between symbols where no symbol names it."""
        i = bisect.bisect_right(self.marks, a) - 1
        lo, hi = self.marks[i], self.marks[i + 1]
        n = self.objs.get(lo, 0)
        if n and a < lo + n:
            return lo, lo + n
        lo += n
        for s, t in self.sections:
            if s <= a < t:
                lo, hi = max(lo, s), min(hi, t)
        return lo, hi

    def fetch(self, pc):
        s = self.seg(pc)
        if pc % 4 or not s or not s[3] & 1 or self.kind(pc) != 'x':
            raise Refused('control flow', f'{pc:#x} is not code')
        w = struct.unpack('<I', self.read(pc, 4))[0]
        if self.forms.owner(w) is None:
            raise Refused('unsupported instruction', f'{w:#010x} at {pc:#x}')
        return w

    def ref(self, v, why):
        """Reached code or data holds the address `v`."""
        if v == ABSENT:
            self.missing[why] = 1; return
        s = self.seg(v)
        if not s:
            return
        if s[3] & 1 and self.kind(v) == 'x':
            if v in self.funcs:
                self.taken.setdefault(v, why)
            else:
                self.labels.setdefault(v, why)
            return
        r = self.extent(v)
        if r not in self.data:
            self.data.add(r)
            for a in range((r[0] + 7) & ~7, r[1] - 7, 8):
                self.ref(self.u64(a), f'data {self.name(r[0])}+{a - r[0]:#x}')

    def explore(self):
        self.insn, self.succ, self.calls = {}, collections.defaultdict(set), collections.defaultdict(set)
        self.data, self.tables, self.taken, self.indirect, self.reached = set(), {}, {}, set(), set()
        self.returns, self.missing, self.owner, self.noreturn, self.states, self.todo = set(), {}, {}, {}, {}, []
        self.labels, self.bases = {}, set()  # addresses inside functions that reached code or data holds, and those that only jump tables add to
        self.enter(self.entry)
        while True:
            if not self.todo and self.indirect:
                for f in sorted(set(self.taken) - self.reached):
                    self.enter(f)
            if not self.todo:  # code after a call counts as reached once the callee can return
                for pc, (t, st) in sorted(self.noreturn.items()):
                    if self.may_return(t, set()):
                        del self.noreturn[pc]; self.go(pc, pc + 4, st)
            if not self.todo:
                break
            self.visit(self.todo.pop())
        if self.missing:
            raise Refused('missing symbol', f'one of {", ".join(self.names[ABSENT])} is used at {next(iter(self.missing))}')
        # An indirect branch without a table is a tail call to a function. If an address inside a function is around, as
        # with a computed goto, the branch could go there, and that code would be missing from the image.
        inside = sorted(set(self.labels) - self.bases)
        tail = sorted(p for p in self.indirect if self.insn[p] >> 21 & 15 == 0)
        if inside and tail:
            raise Refused('unresolved indirect jump', f'{tail[0]:#x} could go to {inside[0]:#x}, which {self.labels[inside[0]]} holds')
        return self

    def enter(self, f):
        if f not in self.reached:
            self.reached.add(f)
            if f not in self.states:
                self.states[f], self.owner[f] = State(), f
            else:  # reached before by a jump: nothing is known about the registers of a new caller
                self.states[f].ub, self.states[f].cmp = {}, None
            self.todo.append(f)

    def go(self, pc, t, st):
        """`pc` can go on at `t` with `st`."""
        self.succ[pc].add(t)
        if t not in self.states:
            self.states[t], self.owner[t] = st.copy(), self.owner[pc]
            self.todo.append(t)
        elif self.states[t].join(st):
            self.todo.append(t)

    def call(self, pc, t):
        if t == ABSENT:
            self.missing[f'{self.name(self.owner[pc])}+{pc - self.owner[pc]:#x}'] = 1
        else:
            self.calls[pc].add(t); self.enter(t)

    def jump(self, pc, t, st):
        """A direct branch: to another function it is a tail call."""
        if t == ABSENT or t in self.funcs and t != self.owner[pc]:
            self.call(pc, t)
        else:
            self.go(pc, t, st)

    def visit(self, pc):
        w = self.fetch(pc)
        self.insn[pc] = w
        fn, nxt, st = self.owner[pc], pc + 4, self.states[pc].copy()
        why = f'{self.name(fn)}+{pc - fn:#x}'
        rd, rn, rm = w & 31, w >> 5 & 31, w >> 16 & 31
        val = lambda r: st.v.get(r, frozenset()) if r != 31 else frozenset()
        top = w >> 25 & 15
        # branches and system
        if top in (10, 11):
            if w >> 26 & 31 == 5:  # B, BL
                t = pc + 4 * sx(w & 0x3ffffff, 26)
                if w >> 31:
                    st.kill(*range(19), 30); st.cmp = None
                    self.call(pc, t)
                    if pc not in self.succ or nxt not in self.succ[pc]:
                        old = self.noreturn.get(pc)  # until the callee is seen to return
                        self.noreturn[pc] = (t, st)
                        if old:
                            old[1].join(st); self.noreturn[pc] = (t, old[1])
                    else:
                        self.go(pc, nxt, st)
                else:
                    self.jump(pc, t, st)
            elif w >> 25 == 0x6b:  # BR, BLR, RET
                op = w >> 21 & 15
                if op == 2:
                    self.returns.add(pc)
                elif op == 1:
                    st.kill(*range(19), 30); st.cmp = None
                    self.indirect.add(pc); self.go(pc, nxt, st)
                else:
                    js = [x for x in val(rn) if x[0] == 'j']
                    if ('u',) in val(rn) or any(x[0] == 'a' for x in val(rn)) and not all(x[1] in self.funcs for x in val(rn) if x[0] == 'a'):
                        raise Refused('unresolved indirect jump', f'at {pc:#x}')
                    for t in sorted({t for j in js for t in self.table(pc, *j[1:])}):
                        self.go(pc, t, st)
                    if not js:  # an indirect tail call
                        self.indirect.add(pc)
            elif w >> 24 == 0x54:  # B.cond
                c, a, b = w & 15, st.copy(), st.copy()
                if st.cmp:  # an unsigned bound on one of the two ways
                    r, n, x = st.cmp
                    for s, below in ((a, {9: n, 3: n - 1, 0: n}), (b, {8: n, 2: n - 1, 1: n})):
                        if c in below:
                            s.ub[r] = min(s.ub.get(r, 1 << 64), below[c])
                self.jump(pc, pc + 4 * sx(w >> 5 & 0x7ffff, 19), a)
                if c < 14:
                    self.go(pc, nxt, b)
            elif w >> 25 & 63 in (0x1a, 0x1b):  # CBZ, CBNZ, TBZ, TBNZ
                self.jump(pc, pc + 4 * (sx(w >> 5 & 0x7ffff, 19) if w >> 25 & 63 == 0x1a else sx(w >> 5 & 0x3fff, 14)), st)
                self.go(pc, nxt, st)
            elif w >> 21 == 0x6a1:  # BRK
                pass
            else:
                self.go(pc, nxt, st)
            return
        if top in (8, 9):  # immediates
            op = w >> 23 & 7
            if op < 2:  # ADR, ADRP
                imm = sx((w >> 5 & 0x7ffff) << 2 | w >> 29 & 3, 21)
                st.kill(rd)
                if w >> 31:
                    st.v[rd] = frozenset({('p', (pc & ~0xfff) + (imm << 12))})
                else:
                    st.v[rd] = frozenset({('a', pc + imm)}); self.ref(pc + imm, why)
            elif op == 2:  # ADD, SUB
                imm, sub, keep = (w >> 10 & 0xfff) << (12 if w >> 22 & 1 else 0), w >> 30 & 1, frozenset()
                if w >> 31 and rn != 31 and not w >> 29 & 1:
                    for k, a in ((x[0], x[1]) for x in val(rn) if x[0] in 'pa'):
                        a += -imm if sub else imm
                        self.ref(a, why)
                        if k == 'p':
                            keep |= {('a', a)}
                        elif not imm:
                            keep |= {('a', a)}
                if sub and w >> 29 & 1:
                    st.cmp = None
                    if rd == 31:
                        st.cmp = (rn, imm, w >> 31)
                    else:
                        st.kill(rd)
                        if rd != rn:
                            st.cmp = (rn, imm, w >> 31)
                else:
                    if w >> 29 & 1:
                        st.cmp = None
                    if rd != 31:
                        st.kill(rd)
                if keep and rd != 31:
                    st.v[rd] = keep
            else:
                keep = None
                if op == 4 and w >> 29 & 3 in (0, 3) and w >> 22 & 1 == 0 and w >> 16 & 63 == 0:  # AND with low ones
                    keep = (2 << (w >> 10 & 31)) - 1 if w >> 10 & 63 < 32 else None
                if op == 4 and w >> 29 & 3 == 0 and w >> 22 & 1 and w >> 16 & 63 == 0:
                    keep = (2 << (w >> 10 & 63)) - 1
                if op == 6 and w >> 29 & 3 == 2:  # UBFM: UXTB, UBFX, LSR
                    r, s = w >> 16 & 63, w >> 10 & 63
                    keep = (2 << (s - r)) - 1 if r <= s else None
                if op == 4 and w >> 29 & 3 == 3:
                    st.cmp = None
                if rd != 31:
                    st.kill(rd)
                    if keep is not None:
                        st.ub[rd] = keep
        elif top in (5, 13):  # registers
            sf, grp = w >> 31, w >> 24 & 31
            keep, ub = frozenset(), None
            sets = grp in (10, 11) and w >> 29 & (3 if grp == 10 else 1) == (3 if grp == 10 else 1) or grp == 0x1a and w >> 29 & 1
            if grp == 10 and w >> 29 & 3 == 1 and rn == 31 and not w >> 21 & 1 and w >> 10 & 63 == 0:  # MOV
                keep, ub = val(rm) if sf else frozenset(), st.ub.get(rm)
            elif grp == 11 and sf and not w >> 30 & 1 and not w >> 29 & 1:  # ADD
                sh = w >> 10 & 63 if not w >> 21 & 1 else w >> 10 & 7
                keep = frozenset({('u',)})
                js = {('j', a[1], sh, *t[1:]) for a in val(rn) if a[0] == 'a' for t in val(rm) if t[0] == 't'}
                if js and (w >> 21 & 1 or w >> 22 & 3 == 0):
                    keep = frozenset(js)
            elif grp == 0x1a and w >> 21 & 7 == 4 and sf and not w >> 30 & 1 and not w >> 10 & 1:  # CSEL
                keep = val(rn) | val(rm)
            if sets:
                st.cmp = None
            if not (grp == 0x1a and w >> 21 & 7 == 2) and rd != 31:  # all but CCMP and CCMN write rd
                st.kill(rd)
                if keep:
                    st.v[rd] = keep
                if ub is not None:
                    st.ub[rd] = ub
        else:  # loads and stores
            size, cls = w >> 30, w >> 27 & 7
            if cls == 3:  # literal
                a, n = pc + 4 * sx(w >> 5 & 0x7ffff, 19), 8 if size == 1 else 4
                if size < 3:
                    self.data.add((a, a + n)); st.kill(rd)
                    if n == 8:
                        self.ref(self.u64(a), why)
            elif cls == 5:  # pairs
                sh = 3 if size == 2 else 2
                off = 0 if w >> 23 & 3 == 1 else sx(w >> 15 & 127, 7) << sh
                self.access(st, rn, off, why)
                if w >> 22 & 1:
                    st.kill(rd, w >> 10 & 31)
                if w >> 23 & 1 and rn != 31:
                    st.kill(rn)
            elif cls == 1:  # exclusive, acquire, release
                self.access(st, rn, 0, why)
                if w >> 22 & 1:
                    st.kill(rd, *([w >> 10 & 31] if w >> 21 & 1 and not w >> 23 & 1 else []))
                elif not w >> 23 & 1:
                    st.kill(rm)
            else:
                opc, keep, ub, wb = w >> 22 & 3, frozenset(), None, False
                if w >> 24 & 1:
                    self.access(st, rn, (w >> 10 & 0xfff) << size, why)
                elif w >> 21 & 1:  # register offset
                    self.access(st, rn, 0, why)
                    bases = [x[1] for x in val(rn) if x[0] in 'pa']
                    scale = size if w >> 12 & 1 else 0
                    if scale == size and opc:
                        n = st.ub.get(rm)
                        keep = frozenset(('t', b, 1 << size, opc != 1, None if n is None else n + 1) for b in bases)
                else:
                    wb = w >> 10 & 1 == 1
                    self.access(st, rn, 0 if w >> 10 & 3 == 1 else sx(w >> 12 & 0x1ff, 9), why)
                if wb and rn != 31:
                    st.kill(rn)
                if opc and not (size == 3 and opc == 2):
                    st.kill(rd)
                    if opc == 1 and size < 2:
                        ub = (256 << 8 * size) - 1
                    if keep and rd != 31:
                        st.v[rd] = keep
                    if ub is not None and rd != 31:
                        st.ub[rd] = ub
        self.go(pc, nxt, st)

    def access(self, st, rn, off, why):
        for x in st.v.get(rn, ()) if rn != 31 else ():
            if x[0] in 'pa':
                self.ref(x[1] + off, why)

    def table(self, pc, base, shift, tab, n, signed, count):
        """Targets of a jump table with `count` entries."""
        if count is None or count > 4096:
            raise Refused('jump table', f'no bound for the index at {pc:#x}')
        if self.kind(tab) != 'd':
            raise Refused('jump table', f'the table of {pc:#x} is not data')
        out = [base + (int.from_bytes(self.read(tab + n * k, n), 'little', signed=signed) << shift) for k in range(count)]
        for k, t in enumerate(out):
            if t % 4 or self.kind(t) != 'x' or not self.owner[pc] <= t < self.owner[pc] + (self.funcs[self.owner[pc]] or 1 << 32):
                raise Refused('jump table', f'entry {k} of the table at {tab:#x} leads to {t:#x}')
        self.data.add((tab, tab + n * count)); self.tables[pc] = out; self.bases.add(base)
        return out

    def may_return(self, f, seen):
        if f in seen:
            return False
        seen.add(f)
        mine = [p for p in self.insn if self.owner[p] == f]
        return any(p in self.returns or p in self.indirect and self.insn[p] >> 21 & 15 == 0 or
                   self.insn[p] >> 26 != 0x25 and any(self.may_return(t, seen) for t in self.calls.get(p, ())) for p in mine)

    def ranges(self):
        """The bytes to import: whole reached functions, literals, tables and data objects, merged."""
        r = {(a, a + 4) for a in self.insn} | set(self.data)
        for f in self.reached:
            n = self.funcs.get(f, 0)
            if n:
                r.add((f, f + n))
        r = [(max(a, s[0]), min(b, s[0] + s[1])) for a, b in r for s in self.segs if a < s[0] + s[1] and b > s[0]]
        out = []
        for a, b in sorted(r):
            if out and a <= out[-1][1] + 7 and self.seg(a) is self.seg(out[-1][0]):
                out[-1][1] = max(out[-1][1], b)
            else:
                out.append([a, b])
        return out

    def start_data(self):
        """The image's start data: every writable section of the ELF, whole, as (address, size), whatever the entry reaches.
        Or a cause why this ELF has no such list. Then no theorem from start data is stated, and nothing else changes."""
        out = []
        for a, n, tls in self.wsecs:
            if tls:
                return 'a writable section is thread-local'
            home = [s for s in self.segs if s[0] <= a and a + n <= s[0] + s[1]]
            if len(home) != 1 or not home[0][3] & 2:
                return 'a writable section is not in one writable segment'
            if out and a < out[-1][0] + out[-1][1]:
                return 'writable sections overlap'
            out.append((a, n))
        return out

    def summary(self):
        rs = self.ranges()
        return {'entry': self.entry, 'elf_sha256': sha(self.raw), 'instructions': len(self.insn),
                'functions': len(self.reached), 'indirect_calls': len(self.indirect),
                'indirect_targets': [self.name(f) for f in sorted(self.taken)] if self.indirect else [],
                'dead_indirect_calls': [] if self.taken else [f'{self.name(self.owner[p])}+{p - self.owner[p]:#x}' for p in sorted(self.indirect)],
                'noreturn_calls': len(self.noreturn), 'jump_tables': len(self.tables), 'forms': sorted({self.forms.owner(w) for w in self.insn.values()}),
                'ranges': [{'addr': a, 'size': b - a, 'writable': bool(self.seg(a)[3] & 2), 'code': any(a <= p < b for p in self.reached)} for a, b in rs]}


BLOCK = 1024


def lean_chunk(im, r):
    data = im.read(r['addr'], r['size'])
    blocks = [int.from_bytes(data[i:i + BLOCK], 'little') for i in range(0, len(data), BLOCK)]
    while blocks and not blocks[-1]:
        blocks.pop()
    return f"  ⟨{r['addr']:#x}#64, {r['size']}, [{', '.join(hex(b) for b in blocks)}]⟩"


def lean_start(im):
    """The constant `startData` of Arm64/Machine/StartData.lean, or a comment that says why there is none.
    The bytes come from the load segment, like those of the image."""
    st = im.start_data()
    if isinstance(st, str):
        return f'\n-- No startData: {st}.\n'
    body = '[' + ',\n'.join(lean_chunk(im, {'addr': a, 'size': n}) for a, n in st).strip() + ']'
    return f'''
/-- Every writable section of the ELF with its initial contents, whole. Generated from the ELF alone. -/
def startData : List Chunk := {body}
'''


def lean_module(im, s, ns, extra=''):
    """The Lean value for this image, in the form of Arm64/Machine/Image.lean."""
    part = lambda w: '[' + ',\n'.join(lean_chunk(im, r) for r in s['ranges'] if r['writable'] == w).strip() + ']'
    return f"""import Arm64.Machine.Aapcs
/-! Generated by tools/cohort/importer.py. Do not edit. -/
namespace {ns}
open Arm64.Machine

def image : Image where
  sha256 := "{s['elf_sha256']}"
  entry := {s['entry']:#x}#64
  code := {part(False)}
  data := {part(True)}
{lean_start(im)}{extra}
end {ns}
"""


def listing_of(im, s):
    """What the prover's tools read: instruction addresses, successors and names."""
    return {**s, 'insns': sorted(im.insn), 'succ': {str(k): sorted(v) for k, v in sorted(im.succ.items())},
            'names': {str(f): im.name(f) for f in sorted(im.reached)}}


def main():
    """importer.py ELF NAMESPACE LEAN_FILE JSON_FILE"""
    elf, ns, lean, js = sys.argv[1:]
    im = Image(elf).explore()
    s = im.summary()
    pathlib.Path(lean).write_text(lean_module(im, s, ns))
    pathlib.Path(js).write_text(json.dumps(listing_of(im, s)) + '\n')


if __name__ == '__main__':
    main()
