#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean -DwarningAsError=true tests/Model.lean
python3 -m unittest discover -s tests -v
bridge/check.sh
