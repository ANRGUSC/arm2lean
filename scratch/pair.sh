#!/bin/bash
# base and head on one runner, in turn: scratch/pair.sh BASE HEAD ID...   (numbers only)
I=$(realpath "$ADHOC_IMAGES"); O=$(realpath "$ADHOC_OUT"); ADHOC_IMAGES=$I; ADHOC_OUT=$O; b=$1; h=$2; shift 2; R=$PWD; grep -m1 "model name" /proc/cpuinfo | tee "$ADHOC_OUT/pair.txt"
git fetch -q --depth 1 https://github.com/ANRGUSC/arm2lean $b 2>/dev/null; git fetch -q --depth 1 https://github.com/ANRGUSC/arm2lean $h 2>/dev/null
for v in base head; do c=$b; [ $v = head ] && c=$h; git worktree add -q -f --detach $R/../$v $c || exit 1
  (cd $R/../$v; lake build Arm64.Prove CC2Lean checkproof > /dev/null 2>&1; echo "$v $(git rev-parse --short HEAD) build $?") | tee -a "$ADHOC_OUT/pair.txt"; done
for v in base head base head; do cd $R/../$v; export ARM2LEAN_WORK=$PWD/work ARM2LEAN_EVIDENCE=$PWD/ev PROVE_PARALLEL=1; mkdir -p work ev
  for f in "$@"; do for d in "$ADHOC_IMAGES" "$ADHOC_IMAGES/a64"; do [ -d "$d/$f" ] && cp -r "$d/$f" work/ && cp $d/*.json work/ 2>/dev/null; done; done
  for f in "$@"; do python3 bench/prove.py $f 2>&1 | grep -aE "^$f |Error" | cut -c1-140 | sed "s/^/$v /" | tee -a "$ADHOC_OUT/pair.txt"; done; done; exit 0
