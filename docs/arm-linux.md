# Check the ARM2Lean register-contract wheel on ARM Linux

Use a clean checkout on 64-bit Linux with Python 3.10 or later, venv, pip, setuptools 64 or later, wheel and Lake with the Lean version in `lean-toolchain`. On an RK3588, check that `uname -m` prints `aarch64`. From the repository root, use a fresh output directory.

```sh
out=$(mktemp -d)
python3 -m pip wheel --no-build-isolation --no-deps --wheel-dir "$out" .
python3 tests/install/clean.py "$out"/arm2lean-*.whl --require-arm64
```

This installs the supplied wheel into an isolated temporary environment outside the checkout, prepares the Arm2Lean library and asks Lean to verify unsigned maximum in the bundled AArch64 ELF. It checks the contract and the ELF and certificate digests against the generated report. A successful run prints `aarch64 verify verified` and the wheel digest. Save the log with the tested revision. Run on `ubuntu-24.04-arm` for hosted ARM64 evidence. Omit `--require-arm64` for a Linux host of another architecture.

For an offline Python-only check, use `--emit-only` instead. This installs the wheel in the same clean environment and emits an unchecked certificate. It skips Lake and Lean.

## Limits on RK3588

The checker reads ELF bytes without running the target code. A hosted ARM64 result gives no evidence of execution on RK3588 silicon. The separate [native replay procedure](../campaign/README.md#run-on-an-rk3588) exercises a fixed corpus on a board and compares sampled returns. Do not launch the standalone example ELF directly.

The wheel exposes the register-contract checker. The newer Arm64 machine, call-contract prover, independent judge and cohort tools require a source checkout. See [the instruction profile](semantics.md) and [the call contract](cohort.md#the-call-contract). That profile covers single-threaded user-mode base integer operations. Floating point, SIMD, newer atomic extensions, OS behavior, cache timing, inter-core interactions and differences between RK3588 core types are outside the claim.
