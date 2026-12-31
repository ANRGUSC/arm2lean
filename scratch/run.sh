#!/bin/bash
# Reviewer's controls and attacks for pull request 13 (scratch, not for merging). Usage: scratch/run.sh SECONDS CASE...
W=$(mktemp -d); D=scratch/ex; T=$1; shift
for n in "$@"; do
  if read -r _ e want < <(grep "^$n " scratch/cases.txt); then S=$D/$n; L=$D/$e.elf; else S=examples/functions/contracts/$n; L=examples/functions/elf/$n.elf; want=proved; fi
  X=(); [ -f $S.wit ] && X=(--witness "$(cat $S.wit)")
  A64LOG=$W/$n.log python3 -m tools.prove --elf $L --signature $S.json --contract $S.lean --name $n.contract --out $W/$n --seconds $T "${X[@]}" > $W/log 2>&1
  python3 - "$n" "$W/log" "$want" <<'P' | tee -a $ADHOC_OUT/rows.txt
import sys,json,re
n,l,w=sys.argv[1:]; r={}; t=open(l).read()
for x in t.split('\n'):
    if x.startswith('{') and '}' in x:
        try: r=json.loads(x[:x.rindex('}')+1])
        except ValueError: pass
print(n, 'wanted', w, 'label', r.get('label','no row'), 'claim', r.get('claim'), 'seconds', r.get('seconds'), 'peak_mb', r.get('peak_mb'), 'cause', r.get('cause',''), 'loops', re.findall(r'loops: (\d+) summaries, (\d+) trial', t))
P
  { tail -25 $W/log | cut -c1-700; echo ---- trace; grep -E "loop|summar|since" $W/$n.log | cut -c1-600 | awk '!s[$0]++' | tail -40; } > "$ADHOC_OUT/$n.out"
done
