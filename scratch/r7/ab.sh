#!/bin/bash
# base and head prover in turn on one runner: seconds and peak memory, nothing else
set -u
R=$PWD; O=$ADHOC_OUT/ab.txt; export PROVE_PARALLEL=1
{ echo "files: $(find "$ADHOC_IMAGES" -name '*D30*' | head -3 | sed "s#$ADHOC_IMAGES##")"
git fetch -q --depth=1 origin 59eb175d639e24eff314d43cef13e9d15d300bb4 && git worktree add -q --detach build/base FETCH_HEAD; echo "base $?"
cd build/base; cp -r "$R/.lake" .lake 2>/dev/null; lake build Arm64.Prove CC2Lean checkproof > /dev/null 2>&1; echo "base build $?"; cd "$R"
for d in D30 D08 D38 D48 D10 D01; do for w in "$R/build/wa" "$R/build/wb"; do mkdir -p $w/$d; h=$(python3 -c "import json;print(json.load(open('bench/manifest.json'))['images']['$d']['elf_sha256'])"); f=$(find -L "$ADHOC_IMAGES" -type f -exec sha256sum {} + | grep "^$h" | head -1 | cut -c67-); cp "$f" $w/$d/image.elf; done; done
grep -m1 "model name" /proc/cpuinfo
for k in 1 2; do for d in D30 D48 D08 D38 D10 D01; do
  echo "round $k base $(cd build/base; ARM2LEAN_WORK=$R/build/wa ARM2LEAN_EVIDENCE=$R/build/ea python3 bench/prove.py $d 2>&1 | grep "^$d " | cut -c1-120)"
  echo "round $k head $(ARM2LEAN_WORK=$R/build/wb ARM2LEAN_EVIDENCE=$R/build/eb python3 bench/prove.py $d 2>&1 | grep "^$d " | cut -c1-120)"
done; done; } > "$O" 2>&1
exit 0
