#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
clang --target=aarch64-linux-gnu -O2 -ffreestanding -c bigger.c -o "$tmp/c.o"
rustc --target aarch64-unknown-linux-gnu --crate-type lib -C opt-level=2 -C panic=abort --emit=obj bigger.rs -o "$tmp/rust.o" "$@"
ld.lld -static -e bigger "$tmp/c.o" -o bigger.elf
ld.lld -static -e bigger "$tmp/rust.o" -o rust_bigger.elf
clang --target=aarch64-linux-gnu -Oz -fno-vectorize -ffreestanding -c sum.c -o "$tmp/sum.o"
ld.lld -static -e sum "$tmp/sum.o" -o sum.elf
