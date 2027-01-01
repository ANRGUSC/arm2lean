#!/usr/bin/env python3
"""Writes tables.h: constant tables for the examples whose index has more bits than a proof can go through case by case.

    python3 examples/functions/src/tables.py > examples/functions/src/tables.h

shade_tab: one byte for each of 16384 levels, the square of the level scaled to a byte.
tier_root, tier_leaf: a table in two stages for 65536 codes. tier_root gives the number of one of 101 pieces of 64 entries for
each stretch of 64 codes, the low six bits of the code pick the entry in the piece. A piece takes 80 entries, the last 16 are unused.
grade_tab: the grade (1 to 4) of 0 to 4095 points, by three thresholds.

    python3 examples/functions/src/tables.py core > examples/functions/src/layer_weight.c

a source file of its own: the kind of rock (10 to 62) at each of 100000 millimetres of a drill core with 400 layers (`LAYERS`).

    python3 examples/functions/src/tables.py layers     prints the list of layers as the contract of layer_weight has it"""
import sys


def rows(name, ctype, values, per=24):
    out = [f'static const {ctype} {name}[{len(values)}] __attribute__((section(".rodata.{name}"))) = {{']
    out += ['    ' + ', '.join(map(str, values[i:i + per])) + ',' for i in range(0, len(values), per)]
    return '\n'.join(out) + '\n};'


def piece(s):
    """The piece of stretch `s` (the code divided by 64): 100 slopes, every 128 stretches again; the rest share piece 100."""
    return s % 128 if s % 128 < 100 else 100


LAYERS = [(250 * j + 13 * j % 97 if j else 0, 10 + 7 * j % 53) for j in range(400)]   # top in millimetres, kind of rock
if sys.argv[1:] == ['layers']:
    for i in range(0, 400, 10):
        print('  ' + ', '.join(f'({a}, {c})' for a, c in LAYERS[i:i + 10]) + (',' if i < 390 else ''))
    sys.exit()
if sys.argv[1:] == ['core']:
    print('/* written by tables.py core, do not edit */\n#include <stdint.h>')
    ends = [top for top, _ in LAYERS[1:]] + [100000]
    print(rows('core_rock', 'uint8_t', [kind for (top, kind), end in zip(LAYERS, ends) for _ in range(top, end)], 60))
    print("""/* the weight of the rock at a depth in millimetres, in kilograms per cubic metre: 1700 and 23 for each kind before it, stored as a
   number of four bytes; all bits set below the end of the core */
void layer_weight(uint32_t depth, uint32_t *weight) {
  *weight = depth < 100000 ? 1700u + 23u * core_rock[depth] : UINT32_MAX;
}""")
    sys.exit()
print('/* written by tables.py, do not edit */')
print(rows('shade_tab', 'uint8_t', [i * i >> 20 for i in range(16384)]))
print(rows('tier_root', 'uint8_t', [piece(s) for s in range(1024)]))
print(rows('tier_leaf', 'uint8_t', [((low * p) // 32 if p < 100 else 7) if low < 64 else 0 for p in range(101) for low in range(80)]))
print(rows('grade_tab', 'uint8_t', [1 if p < 1200 else 2 if p < 2500 else 3 if p < 3500 else 4 for p in range(4096)]))
