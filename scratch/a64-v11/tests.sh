#!/bin/bash
# Diagnosis on a hosted runner (not evidence, not for merging): the tests of the start-data class, with their whole output.
# Own fixtures only; no cohort function is run.
out=${ADHOC_OUT:-/tmp}
lake env python -m unittest -v "${@:-tests.test_prove}" > "$out/tests.txt" 2>&1
rc=$?
grep -E "^(test_|Ran |OK|FAILED|ERROR|FAIL)" "$out/tests.txt" | cut -c1-200
tail -c 60000 "$out/tests.txt" > "$out/tail.txt"
exit $rc
