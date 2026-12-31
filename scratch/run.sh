#!/bin/bash
# Reviewer's controls and attacks for pull request 14 (scratch, not for merging). Usage: scratch/run.sh CASE...
W=$(mktemp -d); D=scratch/ex
for n in "$@"; do
  if read -r _ e want < <(grep "^$n " scratch/cases.txt); then S=$D/$n; L=$D/$e.elf; else S=examples/functions/contracts/$n; L=examples/functions/elf/$n.elf; want=proved; fi
  A64LOG=$W/$n.log python3 -m tools.prove --elf $L --signature $S.json --contract $S.lean --name $n.contract --out $W/$n > $W/log 2>&1
  python3 - "$n" "$W/log" "$want" <<'P' | tee -a $ADHOC_OUT/rows.txt
import sys,json
n,l,w=sys.argv[1:]; r={}
for x in open(l).read().split('\n'):
    if x.startswith('{') and '}' in x:
        try: r=json.loads(x[:x.rindex('}')+1])
        except ValueError: pass
print(n, 'wanted', w, 'label', r.get('label','no row'), 'seconds', r.get('seconds'), 'peak_mb', r.get('peak_mb'), 'cause', r.get('cause',''))
P
  tail -30 $W/log | cut -c1-500 > "$ADHOC_OUT/$n.out"
done
