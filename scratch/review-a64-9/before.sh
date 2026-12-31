#!/bin/bash
# The tests of the given witness with the driver of the commit before the fix (3daeeda), then with that of the head.
T="tests.test_prove.Prove.test_start_data_with_a_given_witness tests.test_prove.Prove.test_start_data_in_a_row tests.test_prove.Prove.test_start_data_with_a_given_witness_on_it"
cp tools/prove/core.py /tmp/head.py
cp scratch/review-a64-9/core_before.py tools/prove/core.py
echo "driver before the fix"; CI=1 lake env python -m unittest -v $T > "$ADHOC_OUT/before.txt" 2>&1; echo "exit $?"
cp /tmp/head.py tools/prove/core.py
echo "driver of the head"; CI=1 lake env python -m unittest -v $T > "$ADHOC_OUT/head.txt" 2>&1; echo "exit $?"
grep -hE "^(test_|Ran |OK|FAILED|ERROR|FAIL)|\.\.\. " "$ADHOC_OUT/before.txt" "$ADHOC_OUT/head.txt" | cut -c1-200
