#!/bin/bash
# For hosted-run (work in progress): wrong contracts for own examples must not prove; the writable variant must not prove for any data
lake build Arm64.Prove CC2Lean checkproof > /tmp/b.txt 2>&1; echo "build exit $?"
one() { # NAME ELF CONTRACT OUT
  python3 -m tools.prove --elf $2 --signature examples/functions/contracts/$1.json --contract $3 --name $1.contract --out /tmp/w-$4 > /tmp/w-$4.out 2>&1
  tail -1 /tmp/w-$4.out | python3 -c "import sys,json; l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('$4', 'label', d.get('label'), 'cause', d.get('cause'), 'seconds', d.get('seconds'), 'peak', d.get('peak_mb'), 'check', d.get('check_seconds'))" | tee -a "$ADHOC_OUT/rows.txt"
}
for f in scratch/wrong/*.lean; do b=$(basename $f .lean); n=${b%%.*}; one $n examples/functions/elf/$n.elf $f $b; done
[ -f scratch/tier_small_writable.elf ] && one tier_small scratch/tier_small_writable.elf examples/functions/contracts/tier_small.lean writable
exit 0
