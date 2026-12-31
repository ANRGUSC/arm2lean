#!/bin/bash
# For hosted-run (work in progress): build the prover, then prove own examples: scratch/ex.sh NAME...
lake build Arm64.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; rc=$?
grep -E "^error" -A14 "$ADHOC_OUT/build.txt" | head -80 > "$ADHOC_OUT/errors.txt"; rm "$ADHOC_OUT/build.txt"; echo "build exit $rc"; [ $rc = 0 ] || exit 1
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
