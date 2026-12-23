# Checking a return value across ARM64 and RISC-V

The simplest [paired proof](examples/pwm_us.lean) concerns PWM conversion. ARM64 uses LSR and RV32 uses SRLI. Both shift the unsigned input right by four bits. Lean checks that each lifted expression equals unsigned division by 16 on all 32-bit inputs, then uses transitivity to compare the targets. Compare the [machine-level proof for this same pair](../bridge/Corpus.lean) to see where the trust boundaries differ.

## Results

[Per-function proof hashes and native checker dependencies](proofs.tsv)

| Check | Local result | Evidence |
|---|---:|---|
| ARM64 return expression equals contract | 100/100 | [Inputs and linked words](../benchmarks/results.tsv) |
| RV32IM return expression equals contract | 100/100 | [Proof generator](prove.py) |
| ARM64 and RV32IM return expressions agree | 100/100 | [Examples](examples/) |
| Additional AArch64 C functions | 50/50 | [Source](heldout.c) and [compiler output](heldout.tsv) |
| Rattle2Rust adapter | 10 functions from eight files | [Median](examples/rattle_median.lean) |
| QEMU ARM execution | 25,600 matching returns | [Runner](native.py) |
| Generated Lean results against Unicorn | 25,600 per architecture | [Test](check_lift.py) |
| Imported Lean contracts against Z3 | 9,600 evaluations | [Test](check_specs.py) |

All-input results concern 32-bit scalar returns. Execution tests use finite input sets. The additional C suite was authored separately, and we expanded translator coverage after inspecting its instructions. It is a regression suite, not a blind holdout. Both proof generators include case-specific rewrites for difficult arithmetic such as [interpolation](examples/lerp.lean). Reproduction is automatic with those rules present. Coverage on unfamiliar code remains unmeasured.

## Setup

Run from an ARM2Lean checkout with Linux, Git, Python 3.12, rustup, Elan and Clang/LLD. Use QEMU user mode for the x86 Linux replay. The scripts need the repository checkout, including the benchmark data. The minimal installed CLI alone only supports the original commands.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r benchmarks/requirements.txt
mkdir -p build
git clone --depth=1 https://github.com/ANRGUSC/rattle2rust.git build/corpus
git -C build/corpus fetch --depth=1 origin f5c9e8aaf16af174416b9028c21040656dbe7c0e
git -C build/corpus checkout --detach FETCH_HEAD
rustup toolchain install 1.90.0 --profile minimal --target aarch64-unknown-linux-gnu,riscv32im-unknown-none-elf
export RUSTUP_TOOLCHAIN=1.90.0
elan toolchain install "$(cat lean-toolchain)"
export PATH="$(lean --print-prefix)/bin:$PATH"
```

## Run one proof

```sh
python3 -m arm2lean ports build/corpus/diverse --only pwm_us
lean build/both/pwm_us.lean
```

The fast command reads the recorded machine words, constant pools and pinned independent contracts. Use `--mode a64` to check just ARM or `--mode rv32` to check just RISC-V. Omit `--only` for all 100. Each run writes Lean source, solver logs and a fresh JSON report in its mode directory. A failed or interrupted run may leave old source files, so check the current report and exit code.

Run `campaign/check.sh` for the full x86 Linux path. This rebuilds both ELFs, checks the linked words and data, executes QEMU, compares each translation with Unicorn, checks the specification importer, runs negative controls and replays both suites and the Rattle adapter. The deliberately wrong shifts should fail their proof attempts. Use `bash check.sh` separately for the instruction-level checks and `bridge/lnsym.sh` for the LNSym comparison.

## Compile actual Rattle source

```sh
python3 -m arm2lean rattle build/corpus build/corpus/examples/median.rt
ls build/rattle/median
```

The [adapter](rattle.py) loads the pinned Rattle2Rust parser, symbolic reference semantics and Rust emitter from Git. It emits Rust, builds both linked ELFs and checks the lifted returns against the translated function body. It accepts selected acyclic scalar functions with at most three u32 arguments and a u32 result. It rejects arithmetic requiring a restricted input domain. It does not prove the frontend correct or certify arbitrary source annotations. The 100-function benchmark follows a separate [direct rustc route](../benchmarks/README.md) for Rust-compatible ports.

## Run on an RK3588

On a board running 64-bit Linux, check that `uname -m` prints `aarch64`. After setup run

```sh
python3 -m campaign.native build/corpus/diverse
```

The runner checks the constant pools and instruction bytes, then installs the same ARM code at its original addresses in a static Linux executable with a test entry point. It runs 256 cases per function and checks the ordered input/output digests. Expect `Native ARM64 100 functions, 25,600 matching returns`. On x86 Linux install qemu-user and append `--qemu`. The harness runs the fixed public corpus. Use only trusted source and toolchain checkouts. The bundled standalone function ELFs expect a caller and should not be launched directly.

## Proof boundaries

- **Expressions.** The trusted Python translators interpret selected ARM64 and RV32IM instructions, including acyclic branches, some two-lane vector operations and fixed table reads. Capstone decodes ARM64. The RV32 path decodes raw words and generates additional load safety obligations. The symbolic calculations assume the specified argument registers, ABI return boundary and fixed read-only data. They do not prove general memory safety, execution time, termination of arbitrary loops or preservation of machine state.
- **Lean.** Each proof quantifies over all input triples. The default bit-vector tactic uses a native certificate checker. The proof driver audits the printed dependencies and accepts only standard Lean axioms and the named native bit-vector checker axioms. In this run 99 of 100 pairs and 30 of 50 C cases used native checking. The generated Lean proofs do not certify the Python translations or ELF parsing.
- **Instruction models.** The three original cross-ISA proofs and the new array-sum theorem use only standard Lean axioms. The [LNSym comparison](../bridge/LNSym.lean) proves agreement on all 16 condition codes, the destination of a specific CSEL and the PC produced by RET X30. It does not establish a general simulation theorem for either symbolic translator.
