#!/bin/bash
# Attack runner of review-a64-8b. NOT FOR MERGING.
S=scratch/review-a64-8b
for x in "$@"; do
  if [ $x = premises ]; then python3 $S/premises.py > "$ADHOC_OUT/premises.txt" 2>&1; cat "$ADHOC_OUT/premises.txt"; continue; fi
  if [ $x = note_bytes ]; then E=examples/functions/elf/note_bytes.elf; C=examples/functions/contracts/note_bytes.lean; G=examples/functions/contracts/note_bytes.json; N=note_bytes.contract
  else e=${x%_bad}; E=$S/$e.elf; C=$S/$x.lean; N=att.contract; G=$S/two.json; case $e in lamp_fold) G=$S/fold.json;; esac; fi
  [ -f $E ] || { echo "example $x: not at this commit"; continue; }
  out=${KEEP:-$(mktemp -d)}
  A64LOG=$out/steps.log python3 -m tools.prove --elf $E --signature $G --contract $C --name $N --out $out > $out/tool.txt 2>&1
  echo "example $x: exit status $?"
  { echo "== $x"; cat $out/tool.txt; echo "-- log"; grep -a "loop summaries\|later loop" $out/steps.log* | cut -c1-300; } > "$ADHOC_OUT/$x.txt" 2>&1
  tail -1 $out/tool.txt
done
