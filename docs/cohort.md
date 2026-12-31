# The shared cohort on AArch64: import, replay and the call contract

This covers measures 2 and 3 of the CC2Lean scorecard on the 50 development functions, and the definition that later proofs use.
Results are in `evidence/cohort-dev.json`.

| Import (measure 2) | Agreement on 200 inputs each (measure 3) |
|---|---|
| 50/50 | 50/50 |

The importer was built while looking at these functions, so the held-out half can come out lower.

## Reproduce

The frozen cohort is not in this repository. Give its folder and the pinned project sources:

```sh
python3 $CC2LEAN_COHORT/fetch_sources.py $CC2LEAN_SRC
rustup target add aarch64-unknown-none-softfloat
pip install unicorn==2.1.4 pyelftools
CC2LEAN_COHORT=/path/to/cohort/dev-v1 CC2LEAN_SRC=/path/to/sources python3 bench/run.py
```

The builds need clang and lld 18.1.3 and rustc 1.100.1. `bench/manifest.json` holds the common flags, versions and the SHA-256 of every
ELF, and the run stops if a rebuilt ELF differs.

## Steps

1. **Build** (`tools/cohort/build.py`). The kit's flags, linked with `bench/image.ld`. Floating point registers are outside the frozen
   instruction list, so C is built with `-mgeneral-regs-only` and Rust for `aarch64-unknown-none-softfloat`.
2. **Import** (`tools/cohort/importer.py`). Follows the code of the final ELF from its entry through branches, calls, jump tables,
   address constants and pointers in data. An indirect call can go to every function whose address is taken in reached code or data.
   An indirect jump without a table counts as a tail call and can go to the same functions. It is refused if its address was computed, or if
   reached code or data holds an address inside a function, as a computed goto does. Also refused are an instruction outside the frozen list and
   a missing symbol that reached code uses.
3. **Byte check** (`tools/cohort/check_image.py`). Reads the ELF and the Lean text again with no code from the importer.
4. **Replay** (`ReplayMain.lean`, `tools/cohort/calls.py`). Each frozen input becomes a call at seeded addresses of any alignment, with random
   values in all registers and flags that the standard leaves open, also above small arguments. Unicorn and the Lean model must agree on the
   exit, x0 to x30, SP, the flags, and every byte of the regions, the stack and the image's data. All other mapped RAM must be unchanged.
   The contract's `post` and the other exit clauses are evaluated on the model's outcome and counted apart.

A run on another side (`CC2LEAN_SIDE`) writes only ids, numbers, hashes and general causes. Each function has a process of its own, and nothing
from an earlier run is reused except an ELF whose hash is in the manifest.

## The call contract

`Arm64/Machine/Aapcs.lean` defines `MeetsContract`. A theorem of this form covers:

| Clause | Content |
|---|---|
| Inputs | All that the contract intends, at all addresses that don't overlap, wrap or equal 0, at any alignment |
| Entry | Arguments in x0 to x7 and in 8-byte stack slots, any bits above a small argument, SP a multiple of 16, the return address in x30, image data as in the ELF |
| Run | Reaches the return address in finitely many steps with no fault, system call or unsupported instruction |
| Exit | `post` true for the low bits of x0, x19 to x29 and SP restored |
| Frame | Memory outside the writable regions, the stack of the call and the image's writable data is unchanged |

`Arm64/Machine/Entry.lean` proves that an entry state exists whenever the addresses fit, so one decidable check per function (`Callable`)
shows that its theorem is not empty.

**Assumed, not proved:** regions and stack are ordinary memory that allows unaligned access, nothing else changes the call's memory, and
the model matches the processor. The model was compared with an emulator here, not with silicon.

- **Globals:** `MeetsContract` starts with the values of the ELF, so for an image with writable data it is about a first call.
  `MeetsContractAnyData` (`Arm64/Machine/AnyData.lean`) is the same claim for any contents of that data at entry.
  `MeetsContractStartData` (`Arm64/Machine/StartData.lean`) is that claim with one more premise: every writable section of the ELF holds
  its start value at entry ([proofs.md](proofs.md), "Start data").
- **Stack:** every claim assumes 8192 bytes of free stack below SP. The number is part of the signature.
- **Small results:** the bits of x0 above the result are unspecified, as AAPCS64 says.
- **x18:** a function may change it. On systems that reserve x18, build with `-ffixed-x18`.
- **Exclusive monitor:** a function may leave it open. The standard says nothing about it. In the model a store-exclusive with a matching monitor
  always succeeds. Hardware may let it fail without a cause, so a proof says nothing about such a failure.
- **Empty regions:** a pointer to a region of length 0 is assumed to be non-null, like any other.
- **Read-only regions:** a function may write to one if it restores the bytes before it returns.
- **Structs passed by value and floating point arguments** can't be stated in a signature.
