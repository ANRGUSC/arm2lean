#!/bin/bash
# proves each contract of scratch/r7 alone, two at a time, 150 seconds each
one() { n=$1; f=$(cat scratch/r7/$n.fn)
 A64LOG=1 python3 -m tools.prove --elf scratch/r7/$f.elf --signature scratch/r7/$n.json --contract scratch/r7/$n.lean --name $n.contract --out build/r7/$n --seconds 150 > build/r7/$n.txt 2>&1
 rc=$?; { echo "$n exit $rc"; tail -c 1500 build/r7/$n.txt; echo; grep -h "loops:\|meets" build/r7/$n/messages.txt | head -4; grep -rhE "error|not shown|not solved" build/r7/$n/messages.txt | head -4 | cut -c1-300; } > "$ADHOC_OUT/$n.txt"; echo "$n exit $rc"; }
export -f one; mkdir -p build/r7
ls scratch/r7/*.fn | xargs -n1 basename | sed 's/\.fn$//' | xargs -P2 -I{} bash -c 'one {}'
exit 0
