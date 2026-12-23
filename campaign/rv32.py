"""Lift the acyclic RV32IM scalar subset directly from linked instruction words.

Return is an ABI boundary. Only x0 and a0..a2 may be read before definition.
The companion validity expression covers every modeled load along the path
to the return. No mnemonic, function name or specification is consulted.
"""


def _signed(n, width):
    return n - ((n >> (width - 1)) << width)


def _lit(n):
    return f"{n & 0xffffffff}#32"


def _lift(row, check):
    words = [int(w, 16) for w in row["rv32_words"].split()]
    if any(not 0 <= w < 2**32 for w in words):
        raise ValueError("invalid RV32 word")
    names = {}

    def bind(expr):
        return names.setdefault(expr, f"rv{len(names)}")

    def load(address):
        base = int(row["rv32_base"], 16)
        data = bytes.fromhex(row["rv32_rodata"])
        if base % 4 or len(data) % 4 or base + len(data) > 2**32 or base < 0:
            raise ValueError("invalid RV32 word table")
        value, valid = "0#32", "false"
        for i in reversed(range(0, len(data), 4)):
            match = bind(f"{address} == {_lit(base+i)}")
            word = int.from_bytes(data[i:i+4], "little")
            value = bind(f"if {match} then {_lit(word)} else {value}")
            valid = bind(f"{match} || {valid}")
        return value, valid

    def walk(pc, regs, seen, safe):
        if pc in seen or pc % 4 or not 0 <= pc < 4 * len(words):
            raise ValueError(f"cycle or invalid RV32 target at offset {pc}")
        seen = seen | {pc}
        w = words[pc // 4]
        op, rd, f3 = w & 127, (w >> 7) & 31, (w >> 12) & 7
        rs1, rs2, f7 = (w >> 15) & 31, (w >> 20) & 31, w >> 25
        imm = _signed(w >> 20, 12)
        if w == 0x00008067:
            return safe if check else regs[10]
        if op == 0x6f and rd == 0:
            off = ((w >> 31) << 20 | (w & 0xff000) | (w >> 20 & 1) << 11
                   | (w >> 21 & 1023) << 1)
            return walk(pc + _signed(off, 21), regs, seen, safe)
        if op == 0x63 and f3 in (0, 1, 4, 5, 6, 7):
            off = ((w >> 31) << 12 | (rd & 1) << 11 | (f7 & 63) << 5 | (rd & 30))
            a, b = regs[rs1], regs[rs2]
            test = {0: f"{a} == {b}", 4: f"BitVec.slt {a} {b}",
                    6: f"BitVec.ult {a} {b}"}[f3 & 6]
            taken = walk(pc + _signed(off, 13), regs, seen, safe)
            fall = walk(pc + 4, regs, seen, safe)
            if f3 & 1:
                taken, fall = fall, taken
            if taken == fall:
                return taken
            return bind(f"if {test} then {taken} else {fall}")

        expr = None
        if op == 0x37:
            expr = _lit(w & 0xfffff000)
        elif op == 3 and f3 == 2:
            address = bind(f"{regs[rs1]} + {_lit(imm)}")
            expr, valid = load(address)
            safe = bind(f"{safe} && {valid}")
        elif op in (0x13, 0x33):
            immediate = op == 0x13
            a = regs[rs1]
            b = _lit(imm) if immediate else regs[rs2]
            if f3 in (1, 5) and (f7 == 0 or (f3 == 5 and f7 == 32 and immediate)):
                count = str(rs2) if immediate else f"({b} &&& 31#32)"
                if f7 == 32:
                    expr = f"BitVec.sshiftRight {a} {count}"
                else:
                    expr = f"{a} {'<<<' if f3 == 1 else '>>>'} {count}"
            elif f3 in (2, 3) and (immediate or f7 == 0):
                cmp = "slt" if f3 == 2 else "ult"
                expr = f"if BitVec.{cmp} {a} {b} then 1#32 else 0#32"
            elif f3 in (0, 4, 6, 7) and (immediate or f7 == 0):
                symbol = {0: "+", 4: "^^^", 6: "|||", 7: "&&&"}[f3]
                expr = f"{a} {symbol} {b}"
            elif not immediate:
                expr = {
                    (32, 0): f"{a} - {b}",
                    (1, 0): f"{a} * {b}",
                    (1, 3): f"BitVec.extractLsb' 32 32 (BitVec.zeroExtend 64 {a} * BitVec.zeroExtend 64 {b})",
                    (1, 5): f"if {b} == 0#32 then 4294967295#32 else {a} / {b}",
                }.get((f7, f3))
        if expr is None:
            raise ValueError(f"unsupported RV32 word {w:08x} at offset {pc}")
        if rd:
            regs = {**regs, rd: bind(expr)}
        return walk(pc + 4, regs, seen, safe)

    try:
        result = walk(0, {0: "0#32", 10: "x", 11: "y", 12: "z"}, set(), "true")
    except KeyError as error:
        raise ValueError(f"undefined RV32 register or image field {error}") from error
    if result == "true":
        return result
    return "(" + "".join(f"let {name} := {expr}; " for expr, name in names.items()) + result + ")"


def lift(row):
    """Lean BitVec 32 expression for a0 on return, under valid(row)."""
    return _lift(row, False)


def valid(row):
    """Lean Bool for all executed loads landing on supplied words."""
    return _lift(row, True)
