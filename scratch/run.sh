#!/bin/bash
# Reviewer's attacks on pull request 6, for hosted-run. Not for merging. Usage: scratch/run.sh CASE...
for n in "$@"; do
  read -r _ elf want < <(grep "^$n " scratch/rv/cases.txt)
  A64LOG=/tmp/$n.log python3 -m tools.prove --elf scratch/rv/$elf.elf --signature scratch/rv/$n.json --contract scratch/rv/$n.lean \
    --name $n.contract --out /tmp/rv-$n > /tmp/$n.out 2>&1
  echo "example $n wanted $want exit $?"
  tail -1 /tmp/$n.out | cut -c1-900
  grep -E "tt:|^bounds" /tmp/$n.log 2>/dev/null | cut -c1-300 | tail -80 > "$ADHOC_OUT/$n.short"
  tail -40 /tmp/$n.out | cut -c1-600 > "$ADHOC_OUT/$n.out"
done
