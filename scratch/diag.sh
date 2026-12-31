#!/bin/bash
# Diagnosis of one function on a hosted runner: times, addresses relative to the start, numbers only. NOT FOR MERGING. scratch/diag.sh ID...
export ARM2LEAN_WORK=$PWD/work ARM2LEAN_EVIDENCE=$PWD/ev PROVE_PARALLEL=1; mkdir -p $ARM2LEAN_WORK $ARM2LEAN_EVIDENCE
grep -m1 "model name" /proc/cpuinfo | tee "$ADHOC_OUT/summary.txt"
for f in "$@"; do
  for d in "$ADHOC_IMAGES" "$ADHOC_IMAGES/a64"; do [ -d "$d/$f" ] && cp -r "$d/$f" $ARM2LEAN_WORK/ && cp $d/*.json $ARM2LEAN_WORK/ 2>/dev/null; done
  rm -f $PWD/log.txt; export A64LOG=$PWD/log.txt
  python3 scratch/mem.py > $PWD/mem.txt & m=$!
  python3 bench/prove.py $f 2>&1 | grep -aE "^$f |Error" | cut -c1-160 | tee -a "$ADHOC_OUT/summary.txt"
  kill $m
  python3 scratch/logstat.py $PWD/log.txt $PWD/mem.txt > "$ADHOC_OUT/$f.txt" 2>&1
done
exit 0
