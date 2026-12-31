#!/bin/bash
# Diagnosis on a hosted runner (not evidence, not for merging): tests of the start-data class with their whole output.
# Own fixtures only; no cohort function is run.
out=${ADHOC_OUT:-/tmp}
CI=1 lake env python -m unittest -v "${@:-tests.test_prove}" > "$out/tests.txt" 2>&1
rc=$?
grep -E "^(test_|Ran |OK|FAILED|ERROR|FAIL)" "$out/tests.txt" | cut -c1-200
grep -n -E "error:|Unknown|unknown|Function expected" "$out/tests.txt" | cut -c1-300 > "$out/errors.txt"
tail -c 60000 "$out/tests.txt" > "$out/tail.txt"
exit $rc
