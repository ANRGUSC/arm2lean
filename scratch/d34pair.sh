#!/bin/bash
# Diagnosis only: one row at the head and at the base (scratch/tobase.patch) in turn on one machine. scratch/d34pair.sh ID ROUNDS PROCESSOR
f=$1; R=$PWD; S=$ADHOC_OUT/summary.txt
grep -m1 "model name" /proc/cpuinfo | tee -a "$S"
if ! grep -q "$3" /proc/cpuinfo; then echo "wrong processor" | tee -a "$S"; exit 0; fi
declare -A T
for v in base head; do
  w=$(mktemp -d)/t; mkdir -p $w; cp -r $R/. $w/; cd $w; T[$v]=$w
  if [ $v = base ]; then git apply scratch/tobase.patch || { echo "patch failed" | tee -a "$S"; exit 1; }; rm -f Arm64/Prove/LoopCell.lean Arm64/Prove/Cells.lean; fi
  s=$(date +%s); lake build Arm64.Prove CC2Lean checkproof > $w/build.txt 2>&1; echo "$v build exit $? seconds $(( $(date +%s) - s ))" | tee -a "$S"
  cd $R
done
for k in $(seq 1 $2); do
  o="base head"; [ $((k % 2)) = 0 ] && o="head base"
  for v in $o; do
    w=${T[$v]}; cd $w; export ARM2LEAN_WORK=$w/work$k ARM2LEAN_EVIDENCE=$w/ev$k PROVE_PARALLEL=1; mkdir -p $ARM2LEAN_WORK $ARM2LEAN_EVIDENCE
    for d in "$ADHOC_IMAGES" "$ADHOC_IMAGES/a64"; do [ -d "$d/$f" ] && cp -r "$d/$f" $ARM2LEAN_WORK/ && cp $d/*.json $ARM2LEAN_WORK/ 2>/dev/null; done
    python3 bench/prove.py $f 2>&1 | grep -aE "^$f |Error" | cut -c1-160 | sed "s/^/round $k $v /" | tee -a "$S"
    rm -rf $ARM2LEAN_WORK; cd $R
  done
done
exit 0
