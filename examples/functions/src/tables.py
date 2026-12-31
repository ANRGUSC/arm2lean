#!/usr/bin/env python3
"""Writes tables.h: constant tables for the examples whose index has more bits than a proof can go through case by case.

    python3 examples/functions/src/tables.py > examples/functions/src/tables.h

shade_tab: one byte for each of 16384 levels, the square of the level scaled to a byte.
tier_root, tier_leaf: a table in two stages for 65536 codes. tier_root gives the number of one of 101 pieces of 64 entries for
each stretch of 64 codes, the low six bits of the code pick the entry in the piece. A piece takes 80 entries, the last 16 are unused.
grade_tab: the grade (1 to 4) of 0 to 4095 points, by three thresholds."""


def rows(name, ctype, values, per=24):
    out = [f'static const {ctype} {name}[{len(values)}] __attribute__((section(".rodata.{name}"))) = {{']
    out += ['    ' + ', '.join(map(str, values[i:i + per])) + ',' for i in range(0, len(values), per)]
    return '\n'.join(out) + '\n};'


def piece(s):
    """The piece of stretch `s` (the code divided by 64): 100 slopes, every 128 stretches again; the rest share piece 100."""
    return s % 128 if s % 128 < 100 else 100


print('/* written by tables.py, do not edit */')
print(rows('shade_tab', 'uint8_t', [i * i >> 20 for i in range(16384)]))
print(rows('tier_root', 'uint8_t', [piece(s) for s in range(1024)]))
print(rows('tier_leaf', 'uint8_t', [((low * p) // 32 if p < 100 else 7) if low < 64 else 0 for p in range(101) for low in range(80)]))
print(rows('grade_tab', 'uint8_t', [1 if p < 1200 else 2 if p < 2500 else 3 if p < 3500 else 4 for p in range(4096)]))
