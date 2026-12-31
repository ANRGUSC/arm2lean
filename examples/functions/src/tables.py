#!/usr/bin/env python3
"""Writes tables.h: constant tables for the examples whose index has more bits than a proof can go through case by case.

    python3 examples/functions/src/tables.py > examples/functions/src/tables.h

shade_tab: one byte for each of 16384 levels, the square of the level scaled to a byte.
tier_root, tier_leaf: a table in two stages for 65536 codes. The high byte of the code picks one of 21 pieces of 256
entries through tier_root (the offset of the piece), the low byte picks the entry in the piece."""


def rows(name, ctype, values, per=24):
    out = [f'static const {ctype} {name}[{len(values)}] __attribute__((section(".rodata.{name}"))) = {{']
    out += ['    ' + ', '.join(map(str, values[i:i + per])) + ',' for i in range(0, len(values), per)]
    return '\n'.join(out) + '\n};'


def piece(h):
    return h % 32 if h % 32 < 20 else 20


print('/* written by tables.py, do not edit */')
print(rows('shade_tab', 'uint8_t', [i * i >> 20 for i in range(16384)]))
print(rows('tier_root', 'uint16_t', [256 * piece(h) for h in range(256)]))
print(rows('tier_leaf', 'uint8_t', [(low * p) // 64 if p < 20 else 7 for p in range(21) for low in range(256)]))
print(rows('grade_tab', 'uint8_t', [1 if p < 1200 else 2 if p < 2500 else 3 if p < 3500 else 4 for p in range(4096)]))
