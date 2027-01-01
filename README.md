# ARM2Lean

ARM2Lean checks small compiled AArch64 functions against register contracts in Lean 4. It also connects their results to [RV2Lean](https://github.com/ANRGUSC/rv2lean) proofs about RV32IM machine code.

[Campaign 3 results and commands](campaign/README.md) · [ARM64 Linux and RK3588](campaign/README.md#run-on-an-rk3588) · [Proof examples](campaign/examples/)

| Question | Evidence |
|---|---|
| Do linked ARM64 and RV32IM instructions return the same specified value for every input? | [100/100 pairs](campaign/instructions.tsv) across six families |
| Can I start from a Rattle source file? | [10 functions from eight files](campaign/examples/linked_median.lean) compiled through Rattle2Rust and proved on both targets |
| Do the extra compiled C expressions match their specifications? | 50/50 AArch64 cases checked in Lean |
| Can whole functions be proved without a hand-written proof? | [44/44 examples](examples/functions) with loops, memory, stack use and calls, each from its ELF, signature and contract ([how](docs/proofs.md)) |
| Does a compiled loop terminate and preserve memory? | [Portable.sum](bridge/SumRV.lean) pairs linked ARM64 C and RV32IM Rust loops for arbitrary 32-bit counts |

[Read a complete proof](campaign/examples/linked_pwm_us.lean). The final statements specify the entry addresses, machine words and data. Lean proves each execution returns the contract value, then derives equality. All 200 links from instructions to expressions use only standard Lean axioms. The final contract proofs for 99 of the 100 pairs also use Lean’s native bit-vector certificate checker.

The benchmark uses [two executable ISA subsets](Machine/). These check scalar return values at the return instruction under fixed entry conventions. ELF extraction, translation of the specification and correspondence between the ISA models and hardware remain assumptions. See [proof boundaries](campaign/README.md#proof-boundaries) and [setup](campaign/README.md#setup).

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

For the standalone ELF commands, `verify` runs Lean. Check the exit status and current JSON report. A failed check can leave an older certificate in place. `scan` inventories functions and `emit` produces unchecked source.

## Standalone ELF checks

* [ELF extraction](arm2lean/elf.py) selects one named function from an unstripped little-endian static AArch64 ET_EXEC. It checks section bounds and the matching executable load segment. Python handles the ELF mapping and register contract translation. Review the literal words and theorem in the certificate.
* [The Lean model](Arm2Lean/Model.lean) decodes the words. [Execution](Arm2Lean/Exec.lean) consumes the supplied straight-line instruction list and requires a final return. The example proofs establish the result, return PC, unchanged memory, stack pointer and all other general registers. Condition flags may change.
* [Automatic proofs](arm2lean/proof.py) cover unshifted register ADD/SUB with or without flag updates, and CMP followed by unsigned CSEL, then RET X30. Use same-width w0–w7 or x0–x7 with unsigned min/max or modular +/−. The model also handles selected LSR and BIC encodings for explicit proofs. [The frame theorem](Arm2Lean/Frame.lean) covers a broader class of bodies.
* The leaf model assumes the supplied instructions execute in order without exceptions. Instruction fetch, alignment faults, OS loading, system calls, concurrency, dynamic linking and general memory operations are outside this model. [Three LNSym checks](bridge/LNSym.lean) cover condition evaluation, the destination value of one CSEL encoding and the return PC of RET X30. They leave the other instructions and hardware correspondence open.

## Check a loop with memory reads

```sh
python3 -m arm2lean verify examples/sum.elf --symbol sum \
  --contracts examples/sum.c --output build/Sum.lean
```

The [nine-instruction routine](examples/sum.c) reads a little-endian array, adds modulo 2³², returns in exactly `4n + 5` steps including RET and leaves memory unchanged. The proof uses induction on the length, total readable byte memory and wrapping 64-bit addresses. It covers the exact compiled loop shape. It does not establish that a caller allocated enough memory. A regression changes the pointer stride and checks rejection.

Run `bridge/sum.sh` after `bash check.sh` to compare this loop with [compiled RV32 Rust](examples/rvsum.rs). Given matching readable input bytes, the pointers can differ. The [paired theorem](bridge/SumRV.lean) proves equal results, termination within `5n + 4` steps on RV32, memory preservation and the exact RV32 load trace. It uses the pinned RV2Lean model and only standard Lean axioms.

## Reproduction and scope

Run `bash check.sh` for model tests, CLI regressions and cross-ISA proofs. The [bridge](bridge/check.sh) fetches a pinned RV2Lean revision and rebuilds the needed modules with ARM2Lean's toolchain. Set `RV2LEAN_DIR` to a clean local copy of that revision to run offline. [Binding checks](bridge/bind.py) compare Lean definitions to the supplied ARM binaries and selected benchmark instruction words.

[Paired benchmark](benchmarks/README.md) · [100 rows and machine words](benchmarks/results.tsv)

The benchmark uses the Rust-compatible scalar subset of Rattle2Rust's diverse suite. It compiles adapted sources directly with rustc. Across 100 functions and 256 test cases per function, both targets matched the shared reference expressions in Unicorn, giving 51,200 successful checks. A deliberately wrong shift yielded 235 mismatches per mutated target. These counts measure finite execution tests. They do not establish source translation correctness, physical RK3588 execution or universal equivalence of all 100 functions.

### Additional proofs using RV2Lean

[Portable.pwm_us and Portable.difference](bridge/Corpus.lean) combine the AArch64 proofs with RV2Lean proofs generated from the RV32 instruction slices. The first returns unsigned `x / 16`. The second returns `x ^ (x & y)`, which the AArch64 compiler implements with a single BIC before returning. These theorems quantify over arbitrary 32-bit inputs under the two execution models. The full 100-pair suite uses a separate [RV32IM decoder and interpreter](Machine/RV32.lean). Only these two benchmark functions have additional proofs against the imported RV2Lean model.

To regenerate the RV32 modules, install the benchmark Python dependencies and run `python3 bridge/generate.py /path/to/pinned/rv2lean` after the bridge check. The checked-in modules allow ordinary verification without installing the benchmark dependencies.

## License

Original project code is available under the [BSD 3-Clause License](LICENSE). Third-party material retains its own terms.
