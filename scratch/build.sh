#!/bin/bash
# For hosted-run --no-build (a64-table, to be removed before review): the build's own messages.
lake build Arm64.Prove checkproof > "$ADHOC_OUT/build.txt" 2>&1; echo "build exit $?"
grep -n "error" "$ADHOC_OUT/build.txt" | cut -c1-200 | head -20 > "$ADHOC_OUT/errors.txt"
