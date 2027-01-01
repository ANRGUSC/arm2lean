#!/bin/bash
# Diagnosis only, by the reviewer of pull request 16. scratch/pair.sh rows ROUNDS ID... | scratch/pair.sh own ROUNDS SECONDS CASE... | scratch/pair.sh fault SECONDS CASE...
# base = scratch/tobase.patch applied to the head; fault = every path theorem of a run with summaries gets a wrong proof (scratch/fault.py), at base and head
m=$1; shift; R=$PWD; S=$ADHOC_OUT/summary.txt
grep -m1 "model name" /proc/cpuinfo | tee -a "$S"
declare -A T
for v in base head; do
  w=$(mktemp -d)/t; mkdir -p $w; cp -r $R/. $w/; cd $w; T[$v]=$w
  if [ $v = base ]; then git apply scratch/tobase.patch || { echo "patch failed" | tee -a "$S"; exit 1; }; fi
  if [ $m = fault ]; then python3 scratch/fault.py || exit 1; fi
  s=$(date +%s); lake build Arm64.Prove CC2Lean checkproof > $w/build.txt 2>&1; echo "$v build exit $? seconds $(( $(date +%s) - s ))" | tee -a "$S"; tail -5 $w/build.txt > "$ADHOC_OUT/build-$v.txt"
  cd $R
done
own() { # version round seconds case
  cd ${T[$1]}; n=$4; W=$(mktemp -d); D=scratch/ex
  if read -r _ e want < <(grep "^$n " scratch/cases.txt); then P=$D/$n; L=$D/$e.elf; else P=examples/functions/contracts/$n; L=examples/functions/elf/$n.elf; want=proved; fi
  X=(); [ -f $P.wit ] && X=(--witness "$(cat $P.wit)")
  A64LOG=$W/trace python3 -m tools.prove --elf $L --signature $P.json --contract $P.lean --name $n.contract --out $W/o --seconds $3 "${X[@]}" > $W/log 2>&1
  python3 - "round $2 $1 $n wanted $want" $W/log <<'P' | tee -a "$S"
import sys,json,re
h,l=sys.argv[1:]; r={}; t=open(l).read()
for x in t.split('\n'):
    if x.startswith('{') and '}' in x:
        try: r=json.loads(x[:x.rindex('}')+1])
        except ValueError: pass
print(h, 'label', r.get('label','no row'), 'claim', r.get('claim'), 'seconds', r.get('seconds'), 'peak_mb', r.get('peak_mb'), 'cause', r.get('cause',''), 'loops', re.findall(r'loops: (\d+) summaries, (\d+) trial', t))
P
  { echo "== $1 round $2 $n"; grep -hE "since:|kernel|error" $W/trace $W/log | cut -c1-300 | awk '!s[$0]++' | tail -12; } >> "$ADHOC_OUT/trace.txt"
  rm -rf $W; cd $R
}
if [ $m = fault ]; then t=$1; shift; for n in "$@"; do for v in base head; do own $v 1 $t $n; done; done; exit 0; fi
q=$1; shift; if [ $m = own ]; then t=$1; shift; fi
for f in "$@"; do for k in $(seq 1 $q); do
  o="base head"; [ $((k % 2)) = 0 ] && o="head base"
  for v in $o; do
    if [ $m = own ]; then own $v $k $t $f; continue; fi
    w=${T[$v]}; cd $w; export ARM2LEAN_WORK=$w/work$k ARM2LEAN_EVIDENCE=$w/ev$k PROVE_PARALLEL=1; mkdir -p $ARM2LEAN_WORK $ARM2LEAN_EVIDENCE
    for d in "$ADHOC_IMAGES" "$ADHOC_IMAGES/a64"; do [ -d "$d/$f" ] && cp -r "$d/$f" $ARM2LEAN_WORK/ && cp $d/*.json $ARM2LEAN_WORK/ 2>/dev/null; done
    python3 bench/prove.py $f 2>&1 | grep -aE "^$f |Error" | cut -c1-160 | sed "s/^/round $k $v /" | tee -a "$S"
    rm -rf $ARM2LEAN_WORK; cd $R
  done
done; done
exit 0
