#!/bin/bash
# For hosted-run (a64-table, work in progress; to be removed before review): proves the named example functions one by one,
# prints one line each and keeps the short step log. Usage: scratch/run.sh NAME...   or   scratch/run.sh tests
if [ "$1" = tests ]; then
  python3 -m unittest tests.test_prove -v > "$ADHOC_OUT/tests.txt" 2>&1; echo "tests exit $?"; tail -5 "$ADHOC_OUT/tests.txt"; exit 0
fi
if [ "$1" = lean ]; then
  lake env lean "$2" > "$ADHOC_OUT/lean.txt" 2>&1; echo "lean exit $?"; grep -c error "$ADHOC_OUT/lean.txt"; exit 0
fi
for n in "$@"; do
  A64SYNC=1 A64LOG=/tmp/$n.log python3 -m tools.prove --elf examples/functions/elf/$n.elf --signature examples/functions/contracts/$n.json \
    --contract examples/functions/contracts/$n.lean --name $n.contract --out /tmp/adhoc-$n > /tmp/$n.out 2>&1
  echo "example $n exit $?"
  tail -1 /tmp/$n.out | python3 -c "import sys,json; l=sys.stdin.read(); d=json.loads(l[:l.rindex('}')+1]); print('example row', 'label', d.get('label'), 'cause', d.get('cause'), 'seconds', d.get('seconds'), 'peak', d.get('peak_mb'), 'check', d.get('check_seconds'))"
  grep -E "^kernel|tt:|nodes done|^open|^omega over|^bounds" /tmp/$n.log | cut -c1-300 | tail -150 > "$ADHOC_OUT/$n.short"
  tail -40 /tmp/$n.out | cut -c1-400 > "$ADHOC_OUT/$n.out"
done
