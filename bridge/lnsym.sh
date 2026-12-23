#!/bin/bash
# Build only the unmodified upstream Arm library. No ELF or documentation tools.
set -euo pipefail
cd "$(dirname "$0")/.."
rev=9dbef107d4ffc5d1e9b0816c5b3f70d97c4de57e
upstream=${LNSYM_DIR:-"$PWD/build/LNSym"}
if [[ ! -d "$upstream" ]]; then
  git init -q "$upstream"
  git -C "$upstream" fetch --depth=1 https://github.com/leanprover/LNSym.git "$rev"
  git -C "$upstream" checkout --detach FETCH_HEAD
fi
test "$(git -C "$upstream" rev-parse HEAD)" = "$rev"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
dir="$PWD/build/lnsym-$rev"
mkdir -p "$dir"
git -C "$upstream" archive "$rev" Arm | tar -xf - -C "$dir"
printf 'name = "engine"\n[[lean_lib]]\nname = "Arm"\n' > "$dir/lakefile.toml"
lake build Arm2Lean
(cd "$dir" && lake build Arm.Insts.DPR.Conditional_select Arm.Insts.BR.Uncond_branch_reg)
LEAN_PATH="$PWD/.lake/build/lib/lean:$dir/.lake/build/lib/lean" lean -DwarningAsError=true bridge/LNSym.lean
