#!/bin/bash
# Diagnosis of one cohort function on a hosted runner (agent a64-d34): numbers and general causes only. NOT FOR MERGING.
# usage: diag.sh ID SECONDS CLAIM...
python3 scratch/a64-d34/diag.py "$@"
