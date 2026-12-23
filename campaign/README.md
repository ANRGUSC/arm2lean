# Checking a return value across ARM64 and RISC-V

For [PWM conversion](examples/linked_pwm_us.lean), the ARM64 code starts with `0x53047c00` and the RV32IM code with `0x00455513`. Lean decodes each word, executes a logical right shift and reaches a return instruction. Both executions yield unsigned division by 16 for every 32-bit input. Changing either shift to five in the final statement breaks the proof even when the lifted expressions stay unchanged.

## Results

[Instruction proof ledger](instructions.tsv) · [Expression proof ledger](proofs.tsv) · [Rattle median example](examples/linked_median.lean)

| Check | Result | Evidence |
|---|---:|---|
| ARM64 execution returns the specified value | 100/100 | [917 instruction words](../Machine/A64.lean) |
| RV32IM execution returns the specified value | 100/100 | [1,235 instruction words](../Machine/RV32.lean) |
| Linked return values agree for all inputs | 100/100 | [Paired theorem generator](machine.py) |
| Lean interpreter results against benchmark vectors | 51,200/51,200 | [Executable replay](execute.py) |
| ARM64 return expression equals contract | 100/100 | [Inputs and linked words](../benchmarks/results.tsv) |
| RV32IM return expression equals contract | 100/100 | [Proof generator](prove.py) |
| ARM64 and RV32IM return expressions agree | 100/100 | [Examples](examples/) |
| Additional AArch64 C functions | 50/50 | [Source](heldout.c) and [compiler output](heldout.tsv) |
| Rattle2Rust adapter | 10 functions from eight files | [Linked median](examples/linked_median.lean) |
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

After setup, rebuild the linked ELFs and check the three final theorems for one function.

```sh
python3 -m arm2lean linked build/corpus/diverse --only pwm_us
LEAN_PATH=build/instructions lean build/instructions/pwm_us.lean
```

Omit `--only pwm_us` to check all 100. The tool writes Lean source, logs and a fresh `build/instructions/report.json`. It checks the ELF symbols, read-only pools and executable segments against the benchmark before generating proofs. Run `python3 -m campaign.execute` to compare both Lean interpreters to the benchmark digests.

For just the expression proofs, use the faster path.

```sh
python3 -m arm2lean ports build/corpus/diverse --only pwm_us
lean build/both/pwm_us.lean
```

The fast command reads the recorded machine words, constant pools and pinned independent contracts. Use `--mode a64` to check just ARM or `--mode rv32` to check just RISC-V. Omit `--only` for all 100. Each run writes Lean source, solver logs and a fresh JSON report in its mode directory. A failed or interrupted run may leave old source files, so check the current report and exit code.

Run `campaign/check.sh` for the full x86 Linux path. This rebuilds both ELFs, checks the linked words and data, executes QEMU, compares each translation with Unicorn, checks the specification importer, runs negative controls and replays both suites and the Rattle adapter. The deliberately wrong shifts should fail their proof attempts. Use `bash check.sh` separately for the instruction-level checks and `bridge/lnsym.sh` for the LNSym comparison.

## Compile actual Rattle source

```sh
python3 -m arm2lean rattle build/corpus build/corpus/examples/median.rt --linked
ls build/rattle/median
```

The [adapter](rattle.py) loads the pinned Rattle2Rust parser, symbolic reference semantics and Rust emitter from Git. It emits Rust, builds both linked ELFs and checks both executions against the translated function body. Omit `--linked` to check only lifted expressions. The [indexed ARM interpreter](../Machine/Control.lean) supports signed branch offsets, including backwards transfers in the median example. It uses the same branch tree as RV32 to represent the two outcomes of each conditional. It accepts selected acyclic scalar functions with at most three u32 arguments and a u32 result. It rejects arithmetic requiring a restricted input domain. It does not prove the frontend correct or certify arbitrary source annotations. The 100-function benchmark follows a separate [direct rustc route](../benchmarks/README.md) for Rust-compatible ports.

## Run on an RK3588

On a board running 64-bit Linux, check that `uname -m` prints `aarch64`. After setup run

```sh
python3 -m campaign.native build/corpus/diverse
```

The runner checks the constant pools and instruction bytes, then installs the same ARM code at its original addresses in a static Linux executable with a test entry point. It runs 256 cases per function and checks the ordered input/output digests. Expect `Native ARM64 100 functions, 25,600 matching returns`. On x86 Linux install qemu-user and append `--qemu`. The harness runs the fixed public corpus. Use only trusted source and toolchain checkouts. The bundled standalone function ELFs expect a caller and should not be launched directly.

## Proof boundaries

- **Linked instructions.** Each `a64_linked` and `rv32_linked` theorem proves the machine yields `some (contract x y z)` for all three 32-bit arguments. This excludes two failing executions being counted as equivalent. The final `linked_portable` theorem follows by transitivity. The [binding tests](test_binding.py) reject stale lifts and unauthorized proof dependencies.
- **Entry and observation.** ARM starts with zero-extended inputs in X0–X2, other registers and flags zero, and two modeled low 32-bit vector lanes. RV32 starts with a0–a2 and x0 defined. Other register reads before initialization fail. Both models use bounded instruction fetch, fixed read-only tables and stop at the ABI return instruction. Success establishes a scalar result within the instruction budget. It leaves return-address validity, the caller’s state, general memory, OS behavior and physical hardware outside the claim.
- **Proof dependencies.** All 200 instruction-to-expression proofs for the ports use standard Lean axioms only. The source and disassembly tools propose expressions, and Lean checks their equality to execution on the actual words. Correct ELF extraction, specification translation and fidelity of the hand-written ISA subsets remain assumptions. These are per-image proofs. They give no general compiler correctness theorem. The [array-sum proof](../bridge/SumRV.lean) uses a separate RV2Lean model with memory, a byte-agreement premise and induction.

- **Expression-only path.** The trusted Python translators interpret selected ARM64 and RV32IM instructions, including acyclic branches, some two-lane vector operations and fixed table reads. Capstone decodes ARM64. The RV32 path decodes raw words and generates additional load safety obligations. The symbolic calculations assume the specified argument registers, ABI return boundary and fixed read-only data. They do not prove general memory safety, execution time, termination of arbitrary loops or preservation of machine state.
- **Lean.** Each proof quantifies over all input triples. The default bit-vector tactic uses a native certificate checker. The proof driver audits the printed dependencies and accepts only standard Lean axioms and the named native bit-vector checker axioms. In this run 99 of 100 pairs and 30 of 50 C cases used native checking. The native checker dependencies are recorded separately from the instruction-to-expression proofs.
- **Instruction models.** The three original cross-ISA proofs and the new array-sum theorem use only standard Lean axioms. The [LNSym comparison](../bridge/LNSym.lean) proves agreement on all 16 condition codes, the destination of a specific CSEL and the PC produced by RET X30. It does not establish a general simulation theorem for either symbolic translator.
