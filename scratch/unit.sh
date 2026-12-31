#!/bin/bash
# the new test, and the tests about loops
python3 -m unittest tests.test_prove -k test_kernel_beside_the_search -k test_loops_in_a_row -k test_goals_that_only_known_counts_settle -k test_summaries_that_do_not_wait -k test_order_of_the_attempts -v 2>&1 | tail -60 | cut -c1-600 | tee $ADHOC_OUT/unit.txt
python3 examples/functions/run.py 2>&1 | cut -c1-200 | tee $ADHOC_OUT/examples.txt
