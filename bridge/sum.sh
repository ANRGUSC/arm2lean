#!/bin/sh
# Run after bridge/check.sh. Optionally rebuild the RV fixture with Rust 1.90.0.
set -eu
cd "$(dirname "$0")/.."
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
rv=${RV2LEAN_DIR:-"$PWD/build/rv2lean"}
test "$(git -C "$rv" rev-parse HEAD)" = 674022be51a0ec34b43f199c234813b130b8546e
git -C "$rv" diff --quiet HEAD --
mkdir -p build
if [ "${1:-}" = "--rebuild" ]; then
  rustc --target riscv32im-unknown-none-elf --crate-type lib --emit=obj \
    -Copt-level=z -Cpanic=abort examples/rvsum.rs -o build/rvsum.o
  ld.lld -static -e sum build/rvsum.o -o build/rvsum.elf
  set -- build/rvsum.elf
fi
export LEAN_PATH="$rv/.lake/build/lib/lean:$PWD/.lake/build/lib/lean:$PWD/build"
lean -DwarningAsError=true --root=bridge -o build/SumRV.olean bridge/SumRV.lean > build/sum.log || { cat build/sum.log; exit 1; }
cat build/sum.log
grep -Fx "'Portable.sum' depends on axioms: [propext, Classical.choice, Quot.sound]" build/sum.log > /dev/null
python3 -m bridge.sum_bind "$@" > build/SumBind.lean
lean -DwarningAsError=true build/SumBind.lean
