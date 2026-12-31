#!/bin/bash
# the same functions at two commits: label, seconds, peak MB, loops message
F=examples/functions
run() { python3 -m tools.prove --elf $2 --signature $3 --contract $4 --name $5.contract --out /tmp/o-$1 "${@:6}" > /tmp/$1.txt 2>&1
  python3 - "$1" <<'P'
import sys,json,re
t=open(f'/tmp/{sys.argv[1]}.txt').read(); l=t.strip().split('\n')[-1]; r=json.loads(l[:l.rindex('}')+1])
m=re.findall(r'loops: (\d+) summaries, (\d+) trial',t)
print('control',file=open(__import__('os').environ['ADHOC_OUT']+'/r.txt','a'),*[sys.argv[1],r['label'],r.get('cause'),'seconds',r['seconds'],'peak',r['peak_mb'],'summaries and trials',m])
P
}
W='{"scalars": [250], "regions": ["0104ff00"]}'
for n in relay_bytes wipe_front clear16 sum8 count_byte find_first; do run $n $F/elf/$n.elf $F/contracts/$n.json $F/contracts/$n.lean $n; done
run lamp_15_notches scratch/c/dim_lamp.elf scratch/c/dim_lamp.json scratch/c/few.lean dim_lamp --witness "$W"
run dim_lamp scratch/c/dim_lamp.elf scratch/c/dim_lamp.json scratch/c/dim_lamp.lean dim_lamp
