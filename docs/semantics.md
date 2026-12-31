# The A64 machine model (`Arm64/Machine`)

One meaning per instruction for all 281 forms of the frozen list `tests/machine/a64-base-integer.json`: the Armv8.0 base integer instructions with loads, stores,
exclusives and barriers. No floating point or SIMD, no system registers, no atomics beyond the base, no pointer authentication.

| File | Content |
|---|---|
| `State.lean` | Registers, flags, memory, region map, checked loads and stores, read-over-write lemmas |
| `Decode.lean` | `Instr` and `decode` |
| `Exec.lean` | `exec` for one instruction, `step`, `run` |
| `Lemmas.lean` | Steps at a known address, conditions after a comparison, composition of runs |
| `Aapcs.lean`, `Entry.lean`, `AnyData.lean`, `StartData.lean` | The call standard ([cohort.md](cohort.md#the-call-contract)) |

The older `Machine/A64.lean` and `Arm2Lean/` are the smaller models of the first campaigns. New work doesn't use them.

## ISA assumptions

- **What a step can do:** go on, end in a `fault` with its kind, meet an `unsupported` word, or make a system call (`svc`), which the caller of `step` serves.
- **Memory:** little-endian and flat, 64-bit addresses. Every access must lie in one region that permits it. Anything else is a fault. Code and constants are read-only,
  and instructions are fetched only from there, so code can't change during a run.
- **Alignment:** ordinary loads and stores work at any address, as on Linux (SCTLR_EL1.A = 0). Exclusive, acquire and release accesses at an address that isn't a multiple of
  their size are faults. An access with SP as its base is a fault unless SP is a multiple of 16. A branch to an address that isn't a multiple of 4 is a fault at the next fetch.
- **Division** by zero gives 0. The most negative number divided by -1 gives itself.
- **One core, nothing else running:** no interrupt, signal or other core changes registers or memory, and memory has no order to observe. Hints, barriers and prefetches do nothing.
- **Exclusives:** the monitor remembers address and size. A store-exclusive without one returns 1. To another address or size than the open load-exclusive it is refused. With a
  matching one it always succeeds, though hardware may let it fail without a cause.
- **Refused words:** everything outside the list, and words of the listed forms that are UNDEFINED, reserved or CONSTRAINED UNPREDICTABLE, such as a load with write-back into its own base.
- **Not modelled:** time, caches, address translation, address tags (top byte ignore), exception levels, self-modifying code.
- **The binary interface** is the 64-bit Arm procedure call standard. Its clauses and assumptions are in [cohort.md](cohort.md#the-call-contract).

## Validation

`lake build a64vec && python3 tests/machine/vectors.py` makes the cases with a fixed seed, runs them in the model and in Unicorn 2.1.4 (Cortex-A72), and compares the counts with
`evidence/instruction-coverage.json`. It takes under a minute.

- **Forms:** All 281 forms passed 80 cases each, with no disagreements on the fields checked. The 22,480 cases break down as follows.
  - In 21,496 normal completions the model and Unicorn agree on the kind of end, X0 to X30, SP, PC, NZCV and the entire data page.
  - For 824 access faults the test compares only the kind of end. A paired access may complete in part before a fault.
  - For 80 SVC and 80 BRK cases it compares the kind of end, X0 to X30, SP and NZCV. It skips PC and memory.

  The script counts all three kinds of comparison toward its 64-case minimum per form. Passing this check does not establish 64 full-state comparisons per form.

- **Decoder:** for 245,948 words the model accepts exactly those that belong to a form and aren't refused, by a second set of rules written in Python from the same knowledge of the manual.
- **Whole functions:** the 50 development functions of the shared cohort, 200 runs each ([cohort.md](cohort.md)).

Limits: the emulator doesn't report the immediate of SVC and BRK, so it is compared with the word. It doesn't check SP or acquire and release alignment, so those faults are not compared. An
emulator is not silicon.
