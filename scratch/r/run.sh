#!/bin/bash
# run.sh NAME.. : each through the normal tool; the row and the messages that say which way it went
grep -m1 "model name" /proc/cpuinfo | tee "$ADHOC_OUT/rows.txt"
for n in "$@"; do d=scratch/r/x; [ -f $d/contracts/$n.json ] || d=examples/functions
  python3 -m tools.prove --elf $d/elf/$n.elf --signature $d/contracts/$n.json --contract $d/contracts/$n.lean --name $n.contract --out out/$n > out_$n.txt 2>&1; rc=$?
  python3 - $n $rc out_$n.txt <<'P' | tee -a "$ADHOC_OUT/rows.txt"
import sys, json, re
n, rc, t = sys.argv[1], sys.argv[2], open(sys.argv[3]).read()
try: r = json.loads([l for l in t.splitlines() if l.startswith('{"')][-1].rsplit('}', 1)[0] + '}')
except Exception as e: r = {}
print(n, 'exit', rc, {k: r.get(k) for k in ('label', 'cause', 'claim', 'seconds', 'rounds_seconds', 'check_seconds', 'peak_mb', 'callable')},
  'limited' if 'this proof has a limit' in t else 'no limit', '| reached' if 'has reached its limit' in t else '', '| failed' if 'this proof has failed' in t else '', '| BY ROUNDS' if 'proved by rounds' in t else '')
P
  (echo "=== $n"; tail -c 2500 out_$n.txt) >> "$ADHOC_OUT/tails.txt"
done; exit 0
