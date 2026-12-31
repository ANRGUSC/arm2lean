#!/bin/bash
# Attack runner of review-a64-8. NOT FOR MERGING.
S=scratch/review-a64-8
for x in "$@"; do
  e=${x%_bad}; e=${e%_last}; s=two; case $e in peek_flip) s=one;; esac
  out=$(mktemp -d)
  A64LOG=$out/steps.log python3 -m tools.prove --elf $S/$e.elf --signature $S/$s.json --contract $S/$x.lean --name att.contract --out $out > $out/tool.txt 2>&1
  echo "example $x: exit status $?"
  { echo "== $x"; cat $out/tool.txt; echo "-- log"; grep -a "summar\|later loop" $out/steps.log* | cut -c1-300; } > "$ADHOC_OUT/$x.txt" 2>&1
  tail -1 $out/tool.txt
done
