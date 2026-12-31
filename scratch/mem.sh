#!/bin/bash
# For hosted-run (a64-table, diagnosis; to be removed before review): memory over time of one cohort row.
# Prints numbers and general step names only: seconds, MB of all lean processes, lines of the step log, the last general marker.
# Usage: scratch/mem.sh ID [sync]
id=$1
[ "$2" = sync ] && export A64SYNC=1
[ "$3" = steps ] && export A64K=1
export A64LOG=/tmp/$id.log PROVE_PARALLEL=1
: > $A64LOG
python3 bench/prove.py $id > /tmp/$id.out 2>&1 &
pid=$!
t0=$(date +%s)
while kill -0 $pid 2>/dev/null; do
  mb=$(ps -eo rss,comm | awk '$2 ~ /lean|checkproof/ {s+=$1} END {print int(s/1024)}')
  mark=$(grep -E "^[0-9]+ tt: (block|nodes done)|^[0-9]+ path|^tt: block rule|^bounds: [0-9]+ facts|^tt: bits" $A64LOG | tail -1 | sed -E 's/^[0-9]+ //; s/, of .*//; s/:? node [0-9]+.*//' | tr -d ',:#' | sed -E 's/[\[\]]//g' | cut -c1-60)
  st=$(grep -E "^[0-9]+ pc [0-9]+ steps [0-9]+" $A64LOG | tail -1 | sed -E 's/.* steps //')
  echo "at $(( $(date +%s) - t0 )) s $mb MB step $st log $(wc -l < $A64LOG) lines kernel $(grep -c "^kernel" $A64LOG) $(grep "^kernel" $A64LOG | tail -1 | cut -c1-60) last $mark" >> "$ADHOC_OUT/mem.txt"
  sleep 2
done
grep -E "^$id " /tmp/$id.out | cut -c1-120 > "$ADHOC_OUT/row.txt"
echo "row done"
grep -cE "^open" $A64LOG
# general step names only: what the search tried and gave up on, without terms
grep -oE "^(tt: (bits [0-9]+, nodes [0-9]+|runs: [a-z ,0-9]+|too many input bits|block rule[^:]*|table index of [0-9]+ bits|new atom)|omega over facts|bounds: [0-9]+ facts|post goal|cut: [a-zA-Z' 0-9]+|bounds: [a-zA-Z' ]+|kernel [0-9]+ ms (runs|cut|goal|path)[a-z: ]*|loop [a-z ]*|summary [a-z ]*)" $A64LOG | uniq -c | tail -400 > "$ADHOC_OUT/steps.txt"
grep -oE "^[0-9]+ pc [0-9]+ steps [0-9]+" $A64LOG | tail -60 >> "$ADHOC_OUT/steps.txt"
