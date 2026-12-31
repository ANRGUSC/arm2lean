#!/usr/bin/env python3
"""Writes tables.h: constant tables for the examples whose index has more bits than a proof can go through case by case.

    python3 examples/functions/src/tables.py > examples/functions/src/tables.h

shade_tab: one byte for each of 16384 levels, the square of the level scaled to a byte.
tier_root, tier_leaf: a table in two stages for 65536 codes. tier_root gives the number of one of 101 pieces of 64 entries for
each stretch of 64 codes, the low six bits of the code pick the entry in the piece. A piece takes 80 entries, the last 16 are unused.
grade_tab: the grade (1 to 4) of 0 to 4095 points, by three thresholds.
watch_root, watch_leaf, watch_rec: who keeps watch in each second of a day. The day has 600 watches of 144 seconds on average (`WATCHES`).
watch_root gives the number of a piece of 32 seconds (36 entries, the last 4 unused), watch_leaf the number of a record, watch_rec the record: a pay rate, the crew and
the watch before it. Crew 1 to 12; several records have the same crew.

    python3 examples/functions/src/tables.py watches     prints the list of watches as the contract of watch_tag has it"""
import sys


def rows(name, ctype, values, per=24):
    out = [f'static const {ctype} {name}[{len(values)}] __attribute__((section(".rodata.{name}"))) = {{']
    out += ['    ' + ', '.join(map(str, values[i:i + per])) + ',' for i in range(0, len(values), per)]
    return '\n'.join(out) + '\n};'


def piece(s):
    """The piece of stretch `s` (the code divided by 64): 100 slopes, every 128 stretches again; the rest share piece 100."""
    return s % 128 if s % 128 < 100 else 100


WATCHES = [(144 * j + 37 * j % 61 if j else 0, 1 + (5 * j + j // 7) % 12) for j in range(600)]   # first second, crew


def watch_tables():
    record = [0] * 86400
    for j, (first, crew) in enumerate(WATCHES):
        for t in range(first, WATCHES[j + 1][0] if j + 1 < len(WATCHES) else 86400):
            record[t] = crew - 1 + 12 * (j % 3)
    pieces, root = {}, []
    for at in range(0, 86400, 32):
        root.append(pieces.setdefault(tuple(record[at:at + 32]), len(pieces)))
    return root, [r for p in pieces for r in p + (0,) * 4], [(1500 + 25 * r, r % 12 + 1, r) for r in range(36)]


if sys.argv[1:] == ['watches']:
    for i in range(0, 600, 12):
        print('  ' + ', '.join(f'({a}, {c})' for a, c in WATCHES[i:i + 12]) + (',' if i + 12 < 600 else ''))
    sys.exit()
print('/* written by tables.py, do not edit */')
print(rows('shade_tab', 'uint8_t', [i * i >> 20 for i in range(16384)]))
print(rows('tier_root', 'uint8_t', [piece(s) for s in range(1024)]))
print(rows('tier_leaf', 'uint8_t', [((low * p) // 32 if p < 100 else 7) if low < 64 else 0 for p in range(101) for low in range(80)]))
print(rows('grade_tab', 'uint8_t', [1 if p < 1200 else 2 if p < 2500 else 3 if p < 3500 else 4 for p in range(4096)]))
root, leaf, rec = watch_tables()
print(rows('watch_root', 'uint16_t', root))
print(rows('watch_leaf', 'uint8_t', leaf))
print(rows('watch_rec', 'struct watch', ['{%d, %d, %d}' % r for r in rec], 6))
