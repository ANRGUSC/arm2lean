#!/bin/bash
# For hosted-run (work in progress): the controls in scratch/ctl, one line each
lake build Arm64.Prove CC2Lean checkproof > /tmp/b.txt 2>&1; echo "build exit $?"
for f in scratch/ctl/*.lean; do n=$(basename $f .lean)
  python3 -m tools.prove --elf scratch/ctl/$n.elf --signature scratch/ctl/$n.json --contract $f --name $n.contract --out /tmp/c-$n > /tmp/c-$n.out 2>&1
  tail -1 /tmp/c-$n.out | python3 -c "import sys,json; l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('control', '$n', 'label', d.get('label'), 'cause', d.get('cause'), 'seconds', d.get('seconds'), 'peak', d.get('peak_mb'))" | tee -a "$ADHOC_OUT/rows.txt"
done

for n in "$@"; do
  base=${n%%:*}; sed="${n#*:}"
  c=examples/functions/contracts/$base.lean
  A64SYNC=1 A64LOG=/tmp/$base.log python3 -m tools.prove --elf examples/functions/elf/$base.elf --signature examples/functions/contracts/$base.json \
    --contract $c --name $base.contract --out /tmp/adhoc-$base > /tmp/$base.out 2>&1
  echo "example $base exit $?"
  tail -1 /tmp/$base.out | python3 -c "import sys,json; l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('example row', 'label', d.get('label'), 'cause', d.get('cause'), 'seconds', d.get('seconds'), 'peak', d.get('peak_mb'), 'check', d.get('check_seconds'))"
  grep -E "cut|cases|^bounds:|runs|tt: |^stride|^post|with loop|^open|^kernel [0-9]{4}" /tmp/$base.log | cut -c1-300 | uniq | tail -120 | head -c 60000 > "$ADHOC_OUT/$base.short"
  grep -E "error" -A6 /tmp/$base.out | cut -c1-400 | head -40 > "$ADHOC_OUT/$base.out"
done
