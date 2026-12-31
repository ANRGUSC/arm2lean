#!/bin/bash
# Measurement only: where one row spends its time, for variants of the prover on one runner. scratch/run.sh ID VARIANT...
f=$1; shift; R=$PWD
grep -m1 "model name" /proc/cpuinfo | tee -a "$ADHOC_OUT/summary.txt"
for v in "$@"; do
  w=$(mktemp -d)/t; mkdir -p $w; cp -r $R/. $w/; cd $w
  for c in ${v//+/ }; do c=${c%%.*}; [ -f scratch/$c.patch ] && git apply scratch/$c.patch; done
  python3 scratch/prof.py $v | tee -a "$ADHOC_OUT/summary.txt"
  s=$(date +%s); lake build Arm64.Prove CC2Lean checkproof > "$ADHOC_OUT/build-${v//+/_}.txt" 2>&1; echo "$v build exit $? seconds $(( $(date +%s) - s ))" | tee -a "$ADHOC_OUT/summary.txt"
  export ARM2LEAN_WORK=$w/work ARM2LEAN_EVIDENCE=$w/ev PROVE_PARALLEL=1; mkdir -p $ARM2LEAN_WORK $ARM2LEAN_EVIDENCE
  for d in "$ADHOC_IMAGES" "$ADHOC_IMAGES/a64"; do [ -d "$d/$f" ] && cp -r "$d/$f" $ARM2LEAN_WORK/ && cp $d/*.json $ARM2LEAN_WORK/ 2>/dev/null; done
  CMPROF= ; [[ $v == *clock* ]] && export CMPROF=$w/events || unset CMPROF
  CPUFILE=$w/cpu python3 bench/prove.py $f 2>&1 | grep -aE "^$f |Error" | cut -c1-160 | sed "s/^/$v /" | tee -a "$ADHOC_OUT/summary.txt"
  python3 scratch/prof2.py $w/events $w/cpu $v 2>&1 | tee -a "$ADHOC_OUT/summary.txt"
  for o in $(find $ARM2LEAN_WORK/proofs -name "*_meets*.out"); do echo "$v $(basename $o)"; grep -aE "^	[a-zA-Z .:]+ [0-9.]+m?s$" $o; grep -a "summar" $o | cut -c1-160; done >> "$ADHOC_OUT/summary.txt"
  for o in $(find $ARM2LEAN_WORK/proofs -name '*_meets.olean'); do lean --run $R/scratch/size.lean $o 2>&1 | cut -c1-200 | sed "s/^/$v /" | tee -a "$ADHOC_OUT/summary.txt"; done
  cd $R
done
exit 0
