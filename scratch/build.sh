#!/bin/bash
# build errors, then examples and trace. scratch/build.sh [EXAMPLE...]
lake build Arm64.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; rc=$?; echo "build $rc"; grep -A25 "error" "$ADHOC_OUT/build.txt" | grep -v "^trace" | head -c 60000 > "$ADHOC_OUT/b" ; mv "$ADHOC_OUT/b" "$ADHOC_OUT/build.txt"
[ $rc = 0 ] || exit 1
shopt -s expand_aliases
for n in "$@"; do
  d=examples/functions; [ -f scratch/ex/$n.json ] && d=scratch/ex
  export A64LOG=$PWD/$n.log; rm -f $A64LOG
  python3 -m tools.prove --elf $d/elf/$n.elf --signature $d/contracts/$n.json --contract $d/contracts/$n.lean --name $n.contract --out out/$n > "$ADHOC_OUT/$n.txt" 2>&1
  grep -aE "rounds|loops:" out/$n/Proof/Image_meets.out >> "$ADHOC_OUT/$n.txt"
  (head -c 300000 $A64LOG; echo; echo ======; tail -c 300000 $A64LOG) > "$ADHOC_OUT/$n.log"
done
exit 0
