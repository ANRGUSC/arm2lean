#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
# Keep the imported RV modules on the same Lean ABI as this checkout.
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
rev=674022be51a0ec34b43f199c234813b130b8546e
rv=${RV2LEAN_DIR:-"$PWD/build/rv2lean"}
if [ ! -d "$rv" ]; then
  git init -q "$rv"
  git -C "$rv" fetch --depth=1 https://github.com/ANRGUSC/rv2lean.git "$rev"
  git -C "$rv" checkout --detach FETCH_HEAD
fi
test "$(git -C "$rv" rev-parse HEAD)" = "$rev"
git -C "$rv" diff --quiet HEAD --
lake build Arm2Lean
(cd "$rv" && lake build Generated.CBigger)
LEAN_PATH="$rv/.lake/build/lib/lean:$PWD/.lake/build/lib/lean" lean -DwarningAsError=true bridge/Portable.lean
mkdir -p build
export LEAN_PATH="$rv/.lake/build/lib/lean:$PWD/.lake/build/lib/lean:$PWD/build"
for name in PwmRV DiffRV; do
  lean -DwarningAsError=true --root=bridge -o "build/$name.olean" "bridge/$name.lean"
done
lean -DwarningAsError=true bridge/Corpus.lean
python3 -m bridge.bind > build/Bind.lean
lean -DwarningAsError=true build/Bind.lean
