#!/bin/bash
mkdir -p build/r7
w() { case $1 in p_semi) echo "[2] [[5, 0x3B]]";; l_pages) echo "[0, 1] [List.replicate 512 0]";; l_300) echo "[1] [List.replicate 300 0]";; esac; }
for n in p_semi l_pages l_300; do python3 -m tools.prove --elf scratch/r7/$(cat scratch/r7/$n.fn).elf --signature scratch/r7/$n.json --contract scratch/r7/$n.lean --name $n.contract --out build/r7/$n --witness "$(w $n)" > build/r7/$n.txt 2>&1
{ echo "$n exit $?"; grep -h "loops:" build/r7/$n.txt; tail -c 900 build/r7/$n.txt; } > "$ADHOC_OUT/$n.txt"; done; exit 0
