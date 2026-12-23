#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean -DwarningAsError=true tests/Model.lean
python3 -m unittest discover -s tests -v
mkdir -p build
bridge/check.sh | tee build/bridge.log
for name in bigger pwm_us difference; do
  grep -Fx "'Portable.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" build/bridge.log > /dev/null
done
