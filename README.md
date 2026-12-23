# ARM2Lean

ARM2Lean checks small compiled AArch64 functions against register contracts in Lean 4. It also connects their results to [RV2Lean](https://github.com/ANRGUSC/rv2lean) proofs about RV32IM machine code.

**Try unsigned maximum.** Clang compares `w0` with `w1`. Rust reverses the operands. The RISC-V function branches. [One theorem](bridge/Portable.lean) proves that all three return the same unsigned maximum for every pair of 32-bit inputs, including ties and values with bit 31 set.

| Implementation | Instructions in the linked function |
|---|---|
| AArch64 C | `cmp w0,w1` · `csel w0,w0,w1,hi` · `ret` |
| AArch64 Rust | `cmp w1,w0` · `csel w0,w1,w0,hi` · `ret` |
| RV32IM C | `bltu a1,a0,+8` · `mv a0,a1` · `ret` |

## Run a proof

Use Linux, Python 3.10+ and [Elan](https://github.com/leanprover/elan). The repository pins Lean 4.37.1. No ARM board, emulator or cross-compiler is needed to verify the bundled examples. Run from the checkout.

```sh
python3 -m arm2lean doctor --prepare
python3 -m arm2lean scan examples/bigger.elf
python3 -m arm2lean verify examples/bigger.elf --symbol bigger \
  --contracts examples/bigger.c --output build/Bigger.lean --report build/result.json
lake env lean build/Bigger.lean
```

[The C contract](examples/bigger.c) is `//@ arm2lean bigger: result == max(w0, w1)`. Try the [Rust version](examples/bigger.rs) with `examples/rust_bigger.elf`. Both example ELFs are static containers for function bytes. Their entry points expect a caller, so do not launch them as Linux applications. To regenerate them use [examples/build.sh](examples/build.sh) with Clang, LLD and Rust with the aarch64-unknown-linux-gnu target installed. Different compiler versions may select other instructions.

Test a deliberately false specification. This command should exit unsuccessfully.

```sh
python3 -m arm2lean verify examples/bigger.elf --symbol bigger \
  --contract 'result == min(w0, w1)' --output build/False.lean
```

Only `verify` runs Lean. Check the exit status and current JSON report. A failed check can leave an older certificate in place. `scan` inventories functions and `emit` produces unchecked source.

## What is checked

* [ELF extraction](arm2lean/elf.py) selects one named function from an unstripped little-endian static AArch64 ET_EXEC. It checks section bounds and the matching executable load segment. Python handles the ELF mapping and register contract translation. Review the literal words and theorem in the certificate.
* [The Lean model](Arm2Lean/Model.lean) decodes the words. [Execution](Arm2Lean/Exec.lean) consumes the supplied straight-line instruction list and requires a final return. The example proofs establish the result, return PC, unchanged memory, stack pointer and all other general registers. Condition flags may change.
* [Automatic proofs](arm2lean/proof.py) cover unshifted register ADD/SUB with or without flag updates, and CMP followed by unsigned CSEL, then RET X30. Use same-width w0–w7 or x0–x7 with unsigned min/max or modular +/−. The model also handles selected LSR and BIC encodings for explicit proofs. [The frame theorem](Arm2Lean/Frame.lean) covers a broader class of bodies.
* The model assumes the supplied instructions execute in order without exceptions. Instruction fetch, alignment faults, OS loading, system calls, concurrency, dynamic linking, loops and general memory operations are outside this prototype. The handwritten semantics have no proved correspondence to Arm's specification or hardware. Neither LNSym nor DeepMind's engine is a dependency.

## Reproduction and scope

Run `bash check.sh` for model tests, CLI regressions and cross-ISA proofs. The [bridge](bridge/check.sh) fetches a pinned RV2Lean revision and rebuilds the needed modules with ARM2Lean's toolchain. Set `RV2LEAN_DIR` to a clean local copy of that revision to run offline. [Binding checks](bridge/bind.py) compare Lean definitions to the supplied ARM binaries and selected benchmark instruction words.

[Paired benchmark](benchmarks/README.md) · [100 rows and machine words](benchmarks/results.tsv)

The benchmark uses the Rust-compatible scalar subset of Rattle2Rust's diverse suite. It compiles adapted sources directly with rustc. Across 100 functions and 256 test cases per function, both targets matched the shared reference expressions in Unicorn, giving 51,200 successful checks. A deliberately wrong shift yielded 235 mismatches per mutated target. These counts measure finite execution tests. They do not establish source translation correctness, physical RK3588 execution or universal equivalence of all 100 functions.

### All-input proofs for two benchmark functions

[Portable.pwm_us and Portable.difference](bridge/Corpus.lean) combine the AArch64 proofs with RV2Lean proofs generated from the RV32 instruction slices. The first returns unsigned `x / 16`. The second returns `x ^ (x & y)`, which the AArch64 compiler implements with a single BIC before returning. These theorems quantify over arbitrary 32-bit inputs under the two execution models. The other 98 benchmark functions have finite test evidence only.

To regenerate the RV32 modules, install the benchmark Python dependencies and run `python3 bridge/generate.py /path/to/pinned/rv2lean` after the bridge check. The checked-in modules allow ordinary verification without installing the benchmark dependencies.
