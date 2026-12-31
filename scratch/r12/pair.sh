#!/bin/bash
# the same cases with this tree's prover, then with that of the base, on one machine
C="fence_coat fence_few fence_all path_255 path_256 far_bands half_metre two_crews post_kind wrong_start wrong_kind wrong_sign wrong_end"
python3 scratch/r12/run.py head $C
bash scratch/r12/run.sh base "$1" $C
