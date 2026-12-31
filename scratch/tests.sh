#!/bin/bash
lake build Arm64.Prove CC2Lean checkproof > "$ADHOC_OUT/build.txt" 2>&1; rc=$?; echo "build $rc"; grep -A25 "error" "$ADHOC_OUT/build.txt" | head -c 40000 > $ADHOC_OUT/e.txt; rm $ADHOC_OUT/build.txt; [ $rc = 0 ] || exit 1
export PATH="$(lean --print-prefix)/bin:$PATH"
for t in "$@"; do python3 -m unittest -v tests.test_prove.Prove.$t; done > "$ADHOC_OUT/tests.txt" 2>&1
tail -c 200000 "$ADHOC_OUT/tests.txt" > $ADHOC_OUT/t; mv $ADHOC_OUT/t $ADHOC_OUT/tests.txt; grep -E "^(OK|FAILED|Ran)" $ADHOC_OUT/tests.txt; exit 0
