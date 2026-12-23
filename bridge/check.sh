#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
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
