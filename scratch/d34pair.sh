#!/bin/bash
# D34 at two commits on one EPYC 7763 machine, in turn (diagnosis only). Usage: scratch/d34pair.sh OTHER ROUNDS
grep -m1 "model name" /proc/cpuinfo
if ! grep -q "EPYC 7763" /proc/cpuinfo; then echo "wrong processor"; exit 0; fi
nproc; ls $ADHOC_IMAGES | head -3; git log --oneline -1
