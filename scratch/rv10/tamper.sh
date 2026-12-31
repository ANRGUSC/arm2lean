#!/bin/bash
# Usage: tamper.sh. Proves D19 as a row does, then changes one of its arithmetic lemmas and asks the judge. Not for merging.
R=$PWD; export ARM2LEAN_WORK=/tmp/w10 ARM2LEAN_EVIDENCE=/tmp/ev10 PROVE_PARALLEL=1
mkdir -p /tmp/w10 /tmp/ev10; cp -r "$ADHOC_IMAGES"/. /tmp/w10/
if [ -n "$1" ]; then O=$1; M=$2; T=$3; CM=$4; C=$5; else
python3 bench/prove.py D19 > /tmp/p10.txt 2>&1; echo "proved exit $?"
python3 -c "
import json; r=json.load(open('/tmp/ev10/proofs-dev.json'))['functions']['D19']; print('row label', r['label'], 'seconds', r['seconds'], 'peak_mb', r['peak_mb'])"
O=/tmp/w10/proofs/D19; M=Cohort.A64.D19; T=meets_any; [ -f $O/Cohort/A64/D19_meets_any.olean ] || T=meets; CM=Cohort.Contracts.D19; C=D19.contract; fi
F=$O/$(echo $M | tr . /)_$T.olean; cp $F /tmp/good.olean
S=$(lean --print-prefix)/lib/lean; L=$R/.lake/build/lib/lean
for k in original same false swap sorry axiom hyp bump drop; do
  cp /tmp/good.olean $F
  if [ $k != original ]; then LEAN_PATH=$L:$O lean --run scratch/rv10/tamper.lean ${M}_$T $F $M.meets $k > /tmp/t.txt 2>&1; echo "tamper $k exit $? $(head -c 300 /tmp/t.txt | tr '\n' ' ')"; fi
  LEAN_PATH=$L:$O .lake/build/bin/checkproof $S $L $O $M $CM $C ${M}_$T $M.meets > /tmp/j.txt 2>&1; echo "judge $k exit $?"
  { echo "== $k"; head -c 160 /tmp/j.txt | head -3; echo; grep -aoE "declaration type mismatch|unknown constant|type mismatch|uses the axiom [A-Za-z]+|application type mismatch" /tmp/j.txt | sort | uniq -c; } >> "$ADHOC_OUT/tamper.txt"
done
cp /tmp/good.olean $F
