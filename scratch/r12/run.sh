#!/bin/bash
# run.sh TAG BASE|- CASE... : own cases with the prover of this tree, or with Arm64 of another commit
tag=$1; base=$2; shift 2
if [ "$base" != - ]; then git fetch -q --depth 1 https://github.com/ANRGUSC/arm2lean "$base" && git rm -q -r --cached Arm64 >/dev/null; rm -rf Arm64; git checkout -q FETCH_HEAD -- Arm64 Arm64.lean 2>/dev/null || git checkout -q FETCH_HEAD -- Arm64
  lake build Arm64.Prove CC2Lean checkproof > "$ADHOC_OUT/build-$tag.txt" 2>&1; echo "build $?"; tail -c 1500 "$ADHOC_OUT/build-$tag.txt" > x && mv x "$ADHOC_OUT/build-$tag.txt"; fi
python3 scratch/r12/run.py "$tag" "$@"
