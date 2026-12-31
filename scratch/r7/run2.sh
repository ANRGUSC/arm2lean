#!/bin/bash
mkdir -p build/r7
w() { python3 -c "import json,sys; n=sys.argv[1]; print(json.dumps({'p_semi': {'scalars': [2], 'regions': ['053b']}, 'l_pages': {'scalars': [0, 1], 'regions': ['00' * 512]}, 'l_300': {'scalars': [1], 'regions': ['00' * 300]}}[n]))" $1; }
for n in p_semi l_pages l_300; do python3 -m tools.prove --elf scratch/r7/$(cat scratch/r7/$n.fn).elf --signature scratch/r7/$n.json --contract scratch/r7/$n.lean --name $n.contract --out build/r7/$n --witness "$(w $n)" > build/r7/$n.txt 2>&1
{ echo "$n exit $?"; grep -h "loops:" build/r7/$n.txt; tail -c 900 build/r7/$n.txt; } > "$ADHOC_OUT/$n.txt"; done; exit 0
