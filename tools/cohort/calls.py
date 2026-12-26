"""The calls of the frozen samples: argument placement by AAPCS64 and a reference run in Unicorn.
Written from the text of the standard, without looking at Arm64/Machine/Aapcs.lean, so that the two check each other."""
import random
from unicorn import Uc, UcError, UC_ARCH_ARM64, UC_MODE_ARM, UC_PROT_ALL, UC_PROT_READ, UC_PROT_EXEC
from unicorn.arm64_const import *
from common import WIDTH

STACK = 8192          # bytes below SP that a call may use
RET = 0x5555_0000_1000               # return address, outside every image
RAM = (0x7F12_3456_0000, 0x20000)    # stack and regions, above 4 GB so that a lost upper half of a pointer shows
TIMEOUT = 20_000_000  # microseconds for one call
REGS = [UC_ARM64_REG_X0 + k for k in range(29)] + [UC_ARM64_REG_X29, UC_ARM64_REG_X30, UC_ARM64_REG_SP]


def junk(a):
    """What memory holds before the call where nothing else is placed."""
    return (a * 73 + (a >> 8) * 151 + 41) & 0xff


class Call:
    """One call: `index`-th sample at addresses drawn from a fixed seed."""
    def __init__(self, fid, index, params, sample):
        rng = random.Random(f'arm2lean-call:{fid}:{index}')
        self.params, (self.scalars, self.regions) = params, sample
        # regions in random order with random gaps at any alignment, below the stack
        self.addr = [0] * len(self.regions)
        a = RAM[0] + rng.randrange(1, 64)
        order = list(range(len(self.regions))); rng.shuffle(order)
        for k in order:
            self.addr[k] = a
            a += len(self.regions[k]) + rng.randrange(1, 24)
        self.sp = (a + STACK + rng.randrange(64) + 15) & ~15
        self.regs = [rng.getrandbits(64) for _ in range(30)] + [RET, self.sp]
        self.before = list(self.regs)  # without the arguments
        self.nzcv = rng.getrandbits(4)
        nxt, self.stack = 0, b''
        si, ri = iter(self.scalars), iter(self.addr)
        for p in params:
            n, v = (8, next(ri)) if p['kind'] == 'region' else (WIDTH[p['kind']], next(si))
            b = v.to_bytes(8, 'little')[:n]
            # the bytes above a small argument keep what was there
            if nxt < 8:
                self.regs[nxt] = int.from_bytes(b + self.regs[nxt].to_bytes(8, 'little')[n:], 'little'); nxt += 1
            else:
                self.stack += b + bytes(junk(self.sp + len(self.stack) + j) for j in range(n, 8))

    def windows(self, data):
        """Every range that the call may write, in a fixed order: regions, stack with arguments, image data."""
        return [(a, len(r)) for a, r in zip(self.addr, self.regions)] + \
               [(self.sp - STACK, STACK + len(self.stack))] + [(r['addr'], r['size']) for r in data]


class Reference:
    """Unicorn with the segments of the ELF, without hooks. The fine check of what a call touches is left to the
    model, whose memory map holds only the ranges of the call."""
    def __init__(self, segs, ranges, entry):
        self.uc, self.entry = Uc(UC_ARCH_ARM64, UC_MODE_ARM), entry
        self.segs, self.data = segs, [r for r in ranges if r['writable']]
        for a, n, _, flags, *_ in segs:
            self.uc.mem_map(a & ~0xfff, (a + n - (a & ~0xfff) + 0xfff) & ~0xfff, UC_PROT_ALL if flags & 2 else UC_PROT_READ | UC_PROT_EXEC)
        self.uc.mem_map(RAM[0], RAM[1], UC_PROT_ALL)
        self.uc.mem_map(RET & ~0xfff, 0x1000, UC_PROT_READ | UC_PROT_EXEC)
        self.fill = bytes(junk(a) for a in range(RAM[0], RAM[0] + RAM[1]))
        for a, _, data, *_ in segs:
            self.uc.mem_write(a, data)

    def run(self, call):
        uc, bad = self.uc, None
        for a, _, data, flags, *_ in self.segs:
            if flags & 2:
                uc.mem_write(a, data)
        uc.mem_write(RAM[0], self.fill)
        for a, r in zip(call.addr, call.regions):
            uc.mem_write(a, bytes(r))
        uc.mem_write(call.sp, call.stack)
        for r, v in zip(REGS, call.regs):
            uc.reg_write(r, v)
        uc.reg_write(UC_ARM64_REG_NZCV, call.nzcv << 28)
        try:
            uc.emu_start(self.entry, RET, timeout=TIMEOUT)
        except UcError as e:
            bad = f'trap: {e}'
        pc = uc.reg_read(UC_ARM64_REG_PC)
        if not bad and pc != RET:
            bad = f'did not return: stopped at {pc:#x}'
        return {'exit': bad or 'return', 'regs': [uc.reg_read(r) for r in REGS], 'nzcv': uc.reg_read(UC_ARM64_REG_NZCV) >> 28,
                'mem': [bytes(uc.mem_read(a, n)) if n else b'' for a, n in call.windows(self.data)], 'rest': self.rest(call)}

    def rest(self, call):
        """Is all other memory as before the call?"""
        now = bytearray(self.uc.mem_read(*RAM))
        for a, n in call.windows([]):
            now[a - RAM[0]:a - RAM[0] + n] = self.fill[a - RAM[0]:a - RAM[0] + n]
        if now != self.fill:
            return False
        for a, n, data, flags, *_ in self.segs:
            if not flags & 2:
                continue
            now, was = bytearray(self.uc.mem_read(a, n)), bytearray(data)
            for r in self.data:
                if a <= r['addr'] < a + n:
                    k = slice(r['addr'] - a, r['addr'] - a + r['size'])
                    now[k] = was[k]
            if now != was:
                return False
        return True
