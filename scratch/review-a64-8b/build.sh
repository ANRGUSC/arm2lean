#!/bin/bash
cd "$(dirname "$0")"; clang -Os -ffreestanding -fno-builtin -ffunction-sections -mgeneral-regs-only --target=aarch64-unknown-none-elf -c att.c -o att.o || exit 1
for f in lamp_halves lamp_cancel lamp_fold lamp_after long_plain long_lamp knob_add; do ld.lld -static --gc-sections --build-id=none -z max-page-size=4096 -T ../../bench/image.ld -e $f -u $f att.o -o $f.elf || exit 1; done; rm att.o
