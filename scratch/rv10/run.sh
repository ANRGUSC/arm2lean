#!/bin/bash
# Reviewer's attacks on pull request 10, for hosted-run. Not for merging. Usage: run.sh CASE...
for n in "$@"; do
  read -r _ elf want < <(grep "^$n " scratch/rv10/cases.txt)
  A64LOG=/tmp/$n.log python3 -m tools.prove --elf scratch/rv10/$elf.elf --signature scratch/rv10/$n.json --contract scratch/rv10/$n.lean \
    --name $n.contract --out /tmp/rv-$n > /tmp/$n.out 2>&1
  echo "example $n wanted $want exit $?"
  tail -40 /tmp/$n.out | cut -c1-900 > "$ADHOC_OUT/$n.out"
  tail -12 /tmp/$n.log | cut -c1-500 >> "$ADHOC_OUT/$n.out"
  cat /tmp/rv-$n/Proof/*.out 2>/dev/null | grep -E "loops:|error|axioms" | cut -c1-600 >> "$ADHOC_OUT/$n.out"
done
