#!/bin/bash
# Own examples of agent a64-d34 on a hosted runner (hosted-run). NOT FOR MERGING.
E=examples/functions; F=tests/fixtures/order; S=scratch/a64-d34/ex
run() {
  out=$(mktemp -d)
  A64LOG=$out/steps.log python3 -m tools.prove --elf "$2" --signature "$3" --contract "$4" --name "$5" --out "$out" > "$out/tool.txt" 2>&1
  echo "example $1: exit status $?"
  python3 scratch/a64-d34/row.py "$1" "$out"
}
for x in "$@"; do case $x in
  relay) run relay_bytes $E/elf/relay_bytes.elf $E/contracts/relay_bytes.json $E/contracts/relay_bytes.lean relay_bytes.contract ;;
  relay_wrong) run relay_wrong $E/elf/relay_bytes.elf $E/contracts/relay_bytes.json $S/relay_wrong.lean relay_bytes.contract ;;
  spread) run spread $S/spread.elf $S/spread.json $S/spread.lean spread_bytes.contract ;;
  veil) run veil $F/veil.elf $S/veil.json $S/veil.lean veil.contract ;;
  veil_reset) run veil_reset $F/veil_reset.elf $S/veil.json $S/veil_reset.lean veil.contract ;;
  veil_wrong) run veil_wrong $F/veil.elf $S/veil.json $S/veil_wrong.lean veil.contract ;;
  *) run "$x" $E/elf/$x.elf $E/contracts/$x.json $E/contracts/$x.lean $x.contract ;;
esac; done
