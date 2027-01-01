#!/bin/bash
# the run by rounds switched off: the tests and the examples must notice
python3 - <<'P'
p='Arm64/Prove/Main.lean'; t=open(p).read(); a='def roundsRun : TacticM Unit := do\n'; assert t.count(a)==1
open(p,'w').write(t.replace(a, a+'  throwError "switched off"\n'))
P
lake build Arm64.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; echo "build $?"; tail -c 2000 "$ADHOC_OUT/build.txt" > b; mv b "$ADHOC_OUT/build.txt"
export PATH="$(lean --print-prefix)/bin:$PATH"
for t in test_rounds_alone test_limit_before_rounds test_rounds; do python3 -m unittest tests.test_prove.Prove.$t > t.txt 2>&1; echo "$t: $(grep -E '^(OK|FAILED)' t.txt)" | tee -a "$ADHOC_OUT/mutate.txt"; done
python3 examples/functions/run.py tile_square scarf_rows pond_days ball_drop echo_count 2>&1 | cut -c1-250 | tee -a "$ADHOC_OUT/mutate.txt"; exit 0
