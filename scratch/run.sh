#!/bin/bash
# Own controls. Scratch, not for merging. Arguments: names (default all)
D=scratch/ex; W=$(mktemp -d); [ $# = 0 ] && set -- r_shift r_count q_turns r_scale own_scale own_loop own_mixed
E=examples/functions
for n in "$@"; do
  D=scratch/ex; S=$D/$n; L=$D/$n.elf; [ -f $L ] || { S=$E/contracts/$n; L=$E/elf/$n.elf; }
  python3 -m tools.prove --elf $L --signature $S.json --contract $S.lean --name $n.contract --out $W/$n > $W/log 2>&1
  python3 - "$n" "$W/log" <<'P' | tee -a $ADHOC_OUT/rows.txt
import sys,json
n,l=sys.argv[1:]; r={}
for x in open(l).read().split('\n'):
    if x.startswith('{') and '}' in x:
        try: r=json.loads(x[:x.rindex('}')+1])
        except ValueError: pass
print(n, r.get('label','no row'), 'seconds', r.get('seconds'), 'peak_mb', r.get('peak_mb'), 'cause', r.get('cause',''))
P
done
