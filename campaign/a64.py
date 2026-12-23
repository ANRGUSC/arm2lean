"""Trusted translation for the frozen A64 subset via Capstone 5.0.6.
Only W0 is observed. Flags model only the predicates consumed by this code.
"""
import struct
import capstone as cs


def imm(s):
    if not s.startswith('#'):
        raise ValueError(s)
    return int(s[1:], 0)


def word(n):
    return f'{n & 0xffffffff}#32'


def field(x, offset, width, signed=False):
    op = 'signExtend' if signed else 'zeroExtend'
    return f"(BitVec.{op} 32 (BitVec.extractLsb' {offset} {width} {x}))"


def modify(x, modifier):
    kind, *shift = modifier.split()
    n = imm(shift[0]) if shift else 0
    if kind in ('sxtb', 'sxth', 'uxtb', 'uxth'):
        x = field(x, 0, 8 if kind.endswith('b') else 16, kind.startswith('s'))
        kind = 'lsl'
    if kind == 'asr':
        return f'(BitVec.sshiftRight {x} {n})'
    op = {'lsl': '<<<', 'lsr': '>>>'}[kind]
    return f'({x} {op} {n})'


def comparison(a, b):
    return dict(eq=f'({a} == {b})', ne=f'({a} != {b})',
                hs=f'(BitVec.ule {b} {a})', lo=f'(BitVec.ult {a} {b})',
                ls=f'(BitVec.ule {a} {b})', hi=f'(BitVec.ult {b} {a})',
                lt=f'(BitVec.slt {a} {b})', gt=f'(BitVec.slt {b} {a})',
                ge=f'(BitVec.sle {b} {a})', mi=f'(BitVec.slt ({a} - {b}) 0#32)')


def conditional_cmp(test, a, b, nzcv):
    n, z, c, v = (bool(nzcv & mask) for mask in (8, 4, 2, 1))
    fallback = dict(eq=z, ne=not z, hs=c, lo=not c, ls=not c or z, hi=c and not z,
                    mi=n, lt=n != v, gt=n == v and not z, ge=n == v)
    return {k: f'(if {test} then {p} else {str(fallback[k]).lower()})'
            for k, p in comparison(a, b).items()}


def binary(op, a, b):
    if op == 'bic':
        return f'({a} &&& (~~~{b}))'
    token = {'add': '+', 'sub': '-', 'mul': '*', 'orr': '|||', 'eor': '^^^',
             'lsl': '<<<', 'lsr': '>>>', 'and': '&&&'}[op]
    return f'({a} {token} {b})'


def pool(row):
    base = int(row['a64_base'], 16)
    words = struct.unpack('<12I', bytes.fromhex(row['a64_rodata']))
    if base != 0x200120 or words != (24, 16, 16, 24, 0x7f0000, 127,
                                     0xfffffff8, 0xfffffff0, 0, 1, 5, 9):
        raise ValueError('unexpected A64 .rodata')
    return words


def vector(op, args, regs, bind):
    """Two 32-bit lanes, including bytewise logic."""
    d, *src = args
    key = d.split('.')[0].replace('d', 'v')

    def lanes(s):
        if s.startswith('w'):
            return (regs[s],) * 2
        if s.startswith('#'):
            return (word(imm(s)),) * 2
        v = regs[s.split('.')[0]]
        if s.endswith('.s[1]'):
            return (v[1],) * 2
        return v

    if op == 'movi':
        n = imm(src[0])
        if d.startswith('d'):
            regs[key] = word(n), word(n >> 32)
        else:
            regs[key] = (word(n << (imm(src[1].split()[1]) if len(src) > 1 else 0)),) * 2
        return
    a = lanes(src[0])
    if op == 'mov' and d.endswith('.s[0]'):
        regs[key] = a[0], regs[key][1]
        return
    if op in ('dup', 'rev64'):
        regs[key] = a if op == 'dup' else a[::-1]
        return

    def lane(i, x, y):
        if op == 'ushl':
            count = int(y.removesuffix('#32')) & 255
            count = count - 256 if count >= 128 else count
            return modify(x, ('lsr' if count < 0 else 'lsl') + f' #{abs(count)}')
        if op == 'sshr':
            return modify(x, 'asr ' + src[1])
        if op in ('cmhi', 'cmgt', 'cmlt'):
            cond = comparison(x, y)[{'cmhi': 'hi', 'cmgt': 'gt', 'cmlt': 'lt'}[op]]
            return f'if {cond} then {word(-1)} else 0#32'
        if op == 'umin':
            return f'if BitVec.ult {x} {y} then {x} else {y}'
        if op in ('bit', 'bif'):
            old = regs[key][i]
            mask = y if op == 'bit' else f'(~~~{y})'
            return f'({old} ^^^ (({old} ^^^ {x}) &&& {mask}))'
        return binary(op, x, y)

    regs[key] = tuple(bind(lane(i, x, y)) for i, (x, y) in enumerate(zip(a, lanes(src[1]))))


def lift(row: dict) -> str:
    code = b''.join(struct.pack('<I', int(w, 16)) for w in row['a64_words'].split())
    pc = int(row['a64_pc'], 16)
    decoder = cs.Cs(cs.CS_ARCH_ARM64, cs.CS_MODE_ARM)
    instructions = {i.address: (i.mnemonic, i.op_str.split(', '))
                    for i in decoder.disasm(code, pc)}
    if len(instructions) * 4 != len(code):
        raise ValueError('incomplete A64 decode')
    lets = []

    def bind(expr):
        name = f'a{len(lets)}'
        lets.append(f'let {name} := {expr}; ')
        return name

    def run(addr, regs, flags, visited=frozenset()):
        def read(s):
            return word(imm(s)) if s.startswith('#') else regs[s]

        def operand(args):
            x = read(args[0])
            if len(args) == 1:
                return x
            if len(args) == 2:
                return modify(x, args[1])
            raise ValueError(args)

        while True:
            if addr in visited or addr not in instructions:
                raise ValueError('cyclic or out-of-range branch')
            visited = visited | {addr}
            op, args = instructions[addr]
            addr += 4
            d, *src = args
            if op == 'b':
                addr = imm(d)
                continue
            if op == 'ret':
                if d not in ('', 'x30'):
                    raise ValueError('nonstandard return register')
                return regs['w0']
            if op == 'nop':
                continue
            if op in ('cbz', 'b.hs'):
                target = imm(args[-1])
                test = f'({read(d)} == 0#32)' if op == 'cbz' else flags['hs']
                yes = run(target, regs.copy(), flags, visited)
                no = run(addr, regs.copy(), flags, visited)
                return f'if {test} then {yes} else {no}'
            if op in ('adr', 'adrp'):
                regs[d] = imm(src[0])
                regs.pop('w' + d[1:], None)
                continue
            if op == 'ldr':
                data = pool(row)
                base = regs[src[0].removeprefix('[')]
                if d.startswith('d') and base == 0x200000 and src[1] in (
                        '#0x120]', '#0x128]', '#0x130]', '#0x138]'):
                    n = (imm(src[1][:-1]) - 0x120) // 4
                    regs['v' + d[1:]] = word(data[n]), word(data[n+1])
                    continue
                if (base != 0x200140 or src != ['[x9', 'w8', 'uxtw #2]']
                        or instructions[addr - 16] != ('and', ['w8', 'w0', '#3'])
                        or instructions[addr - 12][0] != 'nop'
                        or instructions[addr - 8][0] != 'adr'):
                    raise ValueError('unbounded A64 table load')
                index = read('w8')
                expr = ''.join(f'if {index} == {i}#32 then {word(data[8+i])} else '
                               for i in range(3)) + word(data[11])
            elif d.startswith(('v', 'd')):
                vector(op, args, regs, bind)
                continue
            elif op == 'fmov':
                expr = regs['v' + src[0][1:]][0]
            elif op == 'adds':
                a, b = read(src[0]), operand(src[1:])
                expr = binary('add', a, b)
                flags = {'lo': f'(BitVec.ule {a} {expr})'}
            elif op == 'add' and d.startswith('x') and src[2:] == ['uxtw']:
                expr = f'({read(src[0])} + BitVec.zeroExtend 64 {read(src[1])})'
            elif op == 'umull':
                a, b = map(read, src)
                expr = f'(BitVec.zeroExtend 64 {a} * BitVec.zeroExtend 64 {b})'
            elif d.startswith('x') and op == 'lsr':
                expr = modify(read(src[0]), 'lsr ' + src[1])
            elif op in ('cmp', 'ccmp', 'cmn', 'tst'):
                a = read(d)
                if op == 'ccmp':
                    flags = conditional_cmp(flags[src[2]], a, read(src[0]), imm(src[1]))
                else:
                    b = operand(src)
                    if op == 'cmp':
                        flags = comparison(a, b)
                    elif op == 'cmn':
                        # C and not Z: unsigned wrap with nonzero sum.
                        flags = {'hi': f'(BitVec.ult (-{b}) {a} && ({b} != 0#32))'}
                    else:
                        flags = {'eq': f'(({a} &&& {b}) == 0#32)',
                                 'ne': f'(({a} &&& {b}) != 0#32)'}
                continue
            elif op in ('csel', 'csinc', 'csinv', 'cinc', 'cneg', 'cset', 'csetm'):
                cond = flags[src[-1]]
                if op in ('cset', 'csetm'):
                    yes, no = word(1 if op == 'cset' else -1), word(0)
                elif op in ('cinc', 'cneg'):
                    no = read(src[0])
                    yes = f'({no} + 1#32)' if op == 'cinc' else f'(-{no})'
                else:
                    yes, no = map(read, src[:2])
                    if op == 'csinc':
                        no = f'({no} + 1#32)'
                    if op == 'csinv':
                        no = f'(~~~{no})'
                expr = f'if {cond} then {yes} else {no}'
            elif op in ('mov', 'neg', 'mvn', 'sxtb', 'sxth', 'rev'):
                a = read(src[0])
                if op == 'rev':
                    expr = ' ||| '.join(f'({field(a, i, 8)} <<< {24-i})'
                                        for i in range(0, 32, 8))
                elif op.startswith('sxt'):
                    expr = modify(a, op)
                else:
                    expr = {'mov': a, 'neg': f'(-{a})', 'mvn': f'(~~~{a})'}[op]
            elif op in ('ubfx', 'sbfx', 'sbfiz', 'ubfiz', 'bfi', 'bfxil', 'movk'):
                a = read(src[0])
                if op == 'movk':
                    start, width = imm(src[1].split()[1]), 16
                else:
                    start, width = map(imm, src[1:])
                left = start if op in ('movk', 'bfi', 'sbfiz', 'ubfiz') else 0
                part = field(a, 0 if left else start, width, op.startswith('s'))
                expr = f'({part} <<< {left})' if left else part
                if op in ('movk', 'bfi', 'bfxil'):
                    mask = word(~(((1 << width) - 1) << left))
                    expr = f'(({read(d)} &&& {mask}) ||| {expr})'
            elif op in ('lsl', 'lsr', 'asr'):
                a, amount = src
                if amount.startswith('#'):
                    expr = modify(read(a), op + ' ' + amount)
                else:
                    expr = binary(op, read(a), f'({read(amount)} &&& 31#32)')
            elif op == 'madd':
                a, b, c = map(read, src)
                expr = f'({a} * {b} + {c})'
            elif op == 'udiv':
                a, b = map(read, src)
                expr = f'(BitVec.udiv {a} {b})'
            else:
                a, b = read(src[0]), operand(src[1:])
                updates = op in ('subs', 'ands', 'bics')
                expr = binary(op[:-1] if updates else op, a, b)
                if updates:
                    flags = comparison(a, b) if op == 'subs' else {'eq': f'({expr} == 0#32)'}
            if d == 'wzr':
                continue
            regs[d] = bind(expr)
            if d.startswith('x'):
                regs['w' + d[1:]] = f"(BitVec.extractLsb' 0 32 {regs[d]})"
            else:
                # A W-register write also clears the upper half of X.
                regs['x' + d[1:]] = f"(BitVec.zeroExtend 64 {regs[d]})"

    result = run(pc, dict(w0='x', w1='y', w2='z', wzr='0#32'), {})
    return '(' + ''.join(lets) + result + ')'
