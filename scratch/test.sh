#!/bin/bash
# The new test, on this tree
lake env python3 -m unittest -v tests.test_prove -k test_cases_come_before > $ADHOC_OUT/test.txt 2>&1; echo "exit $?"
