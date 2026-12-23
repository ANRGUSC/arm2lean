# Paired execution of 100 embedded scalar ports

[Results](results.tsv) cover every row of the frozen
[diverse benchmark](https://github.com/ANRGUSC/rattle2rust/tree/f5c9e8aaf16af174416b9028c21040656dbe7c0e/diverse).
All 100 functions compiled and returned the expected low 32 bits on both
architectures for all 256 inputs per function. That gives 25,600 checks on
AArch64 and 25,600 on RV32IM. The six families cover signal processing,
control, networking, scheduling, buffers and data structures.

Each row uses the same upstream [functional contract](https://github.com/ANRGUSC/rattle2rust/blob/f5c9e8aaf16af174416b9028c21040656dbe7c0e/diverse/specifications.py)
for both targets. Given the manifest category and ID, the harness constructs
`category(id, x, y, v)` over three 32-bit bitvectors and simplifies it under
concrete substitutions with Z3. For example, `control/pwm_us` specifies
unsigned division of the first word by 16. Unused arguments are ignored.
The inputs comprise 78 boundary triples and 178 seeded pseudorandom triples.
The checksum covers the ordered sequence of little-endian tuples
`(x, y, v, expected)` as four 32-bit words each.

## Reproduce on x86-64 Linux

Use Python 3.12, Git, rustup and Rust 1.90.0. From the repository root run

```sh
set -eu
work=$(mktemp -d)
git clone --filter=blob:none --no-checkout https://github.com/ANRGUSC/rattle2rust.git "$work/rattle2rust"
git -C "$work/rattle2rust" checkout f5c9e8aaf16af174416b9028c21040656dbe7c0e -- diverse/benchmark.tsv diverse/src diverse/specifications.py
python3 -m venv "$work/venv"
. "$work/venv/bin/activate"
python -m pip install -r benchmarks/requirements.txt
export RUSTUP_TOOLCHAIN=1.90.0
rustup toolchain install 1.90.0 --profile minimal
rustup target add aarch64-unknown-linux-gnu riscv32im-unknown-none-elf
python benchmarks/run.py "$work/rattle2rust/diverse" > "$work/replay.tsv"
cmp benchmarks/results.tsv "$work/replay.tsv"
```

An existing checkout also works. The script checks all eight input hashes
before compiling or executing their contents. Set `RUST_SYSROOT` if the
target libraries live in a separate sysroot. The recorded run used the
bundled rust-lld and separate target libraries of the same Rust version.

To exercise the failure path, run each command separately. Each deliberately
changes the linked shift in `pwm_us` from four to five and exits with status
1 after detecting 235 wrong results on the mutated target. The other target
continues to pass.

```sh
python benchmarks/run.py --mutate a64 "$work/rattle2rust/diverse" > "$work/bad-arm.tsv"
python benchmarks/run.py --mutate rv32 "$work/rattle2rust/diverse" > "$work/bad-rv.tsv"
```

## Interpretation

These six Rattle files are in a Rust-compatible subset. The harness combines
them into a no_std crate, annotates one ambiguous literal as `32u32`, requests
helper inlining and exports each port with its original arguments and the C
ABI. It compiles directly with rustc at `-O` and links one static ELF per
target. Unicorn maps the loadable segments, initializes argument registers
and a stack, and runs each entry to a sentinel return address with a
4,096-instruction limit. A failed return or unrestored stack pointer aborts
the run. Capstone checks disassembly lengths. PCs and little-endian
instruction words are shown as hexadecimal integers. The words cover the
function symbols only. Rebuild the ELF for constant data and PC-relative
references. The [linked instruction proofs](../campaign/README.md) cover these words with Lean decoders that extend beyond the standalone ELF command.

The measurements test bounded scalar ports under emulation. They give finite
evidence for the shared contracts. They do not prove universal equivalence,
validate a Rattle compiler, or cover full source libraries, ESP32 sketches,
physical devices, arbitrary machine states or memory effects.
