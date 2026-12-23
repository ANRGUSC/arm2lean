#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
diverse=${1:-build/corpus/diverse}
python3 -m campaign.native "$diverse" --qemu
python3 -m campaign.linked
python3 -m campaign.check_lift a64 build/native/aarch64-unknown-linux-gnu.elf
python3 -m campaign.check_lift rv32 build/native/riscv32im-unknown-none-elf.elf
python3 -m campaign.check_specs "$diverse"
python3 -m campaign.test_negative
python3 -m arm2lean linked "$diverse"
python3 -m campaign.execute
python3 -m campaign.test_binding
python3 -m campaign.prove "$diverse" --mode both
python3 -m campaign.prove "$diverse" --mode heldout
repo=$(dirname "$diverse")
for name in max threshold median mac window midpoint packet fir; do
  python3 -m arm2lean rattle "$repo" "$repo/examples/$name.rt" --linked
done
