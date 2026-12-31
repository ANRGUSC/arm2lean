#!/bin/bash
# For hosted-run (work in progress): the controls in scratch/ctl, one line each
lake build Arm64.Prove CC2Lean checkproof > /tmp/b.txt 2>&1; echo "build exit $?"
for f in scratch/ctl/*.lean; do n=$(basename $f .lean)
  python3 -m tools.prove --elf scratch/ctl/$n.elf --signature scratch/ctl/$n.json --contract $f --name $n.contract --out /tmp/c-$n > /tmp/c-$n.out 2>&1
  tail -1 /tmp/c-$n.out | python3 -c "import sys,json; l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('control', '$n', 'label', d.get('label'), 'cause', d.get('cause'), 'seconds', d.get('seconds'), 'peak', d.get('peak_mb'))" | tee -a "$ADHOC_OUT/rows.txt"
done
exit 0
