# Whole-function proofs

`tools/prove` turns a linked AArch64 ELF, a signature and a contract into the theorem
`MeetsContract image signature contract` ([meaning](cohort.md#the-call-contract)): for every intended input, every valid
placement and every entry state, the compiled code returns without a fault and the contract holds. Lean's kernel checks
it, with the axioms `propext`, `Classical.choice` and `Quot.sound` only. No `native_decide`, no `bv_decide`.

A theorem about no input would be true and worthless. So the tool also proves `Callable image signature contract`: some input that the
contract allows fits into memory. It looks for one at the edges of the types, or takes yours (`--witness`). If it has none, the label is
`inconclusive` and says that the theorem might be empty. Before any proof, a second reader compares the bytes of the image with the ELF.

**Globals.** `MeetsContract` starts with the values that the ELF gives to writable globals. If the image has such data, the tool first tries
`MeetsContractAnyData` (`Arm64/Machine/AnyData.lean`): the same claim for any bytes in them, from which `MeetsContract` follows. Only that one is
`unconditional`.

**Start data** (second class of scorecard v1.1, added on 2026-12-31, after development results were known). If only `MeetsContract` can be
proved, the tool derives one more theorem from it, `MeetsContractStartData image startData signature contract`
(`Arm64/Machine/StartData.lean`). It is `MeetsContractAnyData` with exactly one more premise: every chunk of `startData` holds its start
value at entry. `startData` is a constant of the generated image module: every allocated, writable, non-empty section of the ELF, whole
(`.data` with its bytes, `.bss` as zeros), whatever the function reaches. The importer writes it from the ELF alone, the second reader
compares it with the section headers and the load segments, and no hand takes part. The label is `start-data`, and it is counted beside
`unconditional`, never added to it.
- The step from `MeetsContract` is the lemma `MeetsContract.startData`. Its side condition, that every byte `MeetsContract` fixes lies in a
  writable section with the same value, is evaluated by the kernel. `MeetsContract` fixes fewer bytes (only the ranges that the function
  reaches), so it is the stronger theorem; its premise differs from function to function, which is why it is not the class.
- A `start-data` row also needs `CallableStartData image startData signature contract`: some allowed input fits into memory beside the image
  and beside all start data, so an entry state that meets every premise exists (`CallableStartData.entry`). A placement with a region on a
  writable byte that the function never reaches is outside the theorem. The input is the one the driver was given (every cohort row: the
  smallest of the frozen samples at its addresses; `--witness`), checked by the kernel, or else one that Lean finds at the edges of the types.
- What the theorem covers: a call in a state where the image's writable memory is as the ELF sets it. It says nothing about other start
  states. Nothing shows that a caller is in such a state, and a function that changes this memory (a counter, an allocator) leaves the
  premise false for its next call.
- Cost of the side condition in the kernel: zeros are compared by their bounds, stored bytes block by block where a reached range starts a
  whole number of 1024-byte blocks into its section (64 KB of nonzero bytes: 0.6 s for the whole file on a hosted runner), and one by one
  otherwise (60 KB: 22 s and 3.3 GB). The step runs in the 15 s that the tool keeps back, so a function that reaches tens of kilobytes of
  initialised data from the middle of a section stays `conditional`, with `start` = "time limit".
- Anything else stays `conditional` and is never counted. The row says why in `not_start_data` and `start`: a reached range holds bytes
  outside the writable sections (padding between two sections that the importer joined into one range), no input was shown to fit, the
  ELF has no usable list (a thread-local, unloaded or overlapping writable section), the small theorems ran out of time, or Lean refused
  the witness for another reason (that would be a fault of the tool, and the row says so instead of "no input").
- Rows with `start-data` or `conditional` record in `any_data` why the stronger claim was not proved. A limit there means that nobody knows
  whether it holds.

**Order of the two claims.** The stronger claim comes first. If its run without loop summaries (10.) has read a byte of writable data as the call
finds it, an unknown byte in that claim, and fails, its run with summaries waits (`prove_contract_early`): `MeetsContract` is tried next, and then the stronger claim
once more, with summaries from the start (`prove_contract_summaries`) and the time that is left; the row has the seconds of that last attempt as `upgrade_seconds`.
It is the same run for a stronger claim, so it is not started if less time is left than that run took for `MeetsContract` (`upgrade_needs`): then `upgrade_seconds` is 0, and
the stronger claim has failed without summaries and had no time with them. A first attempt that reads no start data, or that
needs no second run, goes as before: no run of the old order is left out, and only an attempt that has read start data changes its place.

**The judge.** A contract is a Lean file, and a Lean file can change what later text means, `#print axioms` included. So the label doesn't come from
Lean's output. `checkproof` (`CheckMain.lean`), a separate process, reads the compiled theorem as plain constants, without the contract's syntax or
initialisers. It has the kernel check the image, the contract and the proof again on top of the library alone, compares the type of the
theorem as an expression with the claims about the image, signature and contract of the expected modules, collects the axioms itself and
decides the label (`label` in `CheckMain.lean`; the Python driver copies it). `start-data` is the label of the one statement above with the
generated list, judged together with its witness. The same statement with any other list (a part of it, a longer one, an equal one under
another name) or a claim behind extra hypotheses is `conditional`, with the reason in its line. Three lemmas beside `label` are checked at
every build: `start-data` is given to that statement only, the two older claims are labelled as before, and nothing else is `unconditional`. Hashes show that
the compiled library, the judge and the image didn't change while the contract was compiled. A contract still runs as code while Lean
compiles it, so compile only contracts that you would run.

```sh
lake build Arm64.Prove checkproof
python3 -m tools.prove --elf examples/functions/elf/clamp_u32.elf \
  --signature examples/functions/contracts/clamp_u32.json --contract examples/functions/contracts/clamp_u32.lean \
  --name clamp_u32.contract --out build/clamp        # exit code 0: proved
python3 examples/functions/run.py                    # all 22 example functions
```

## How it works

1. `Start.lean`: one theorem reduces `MeetsContract` to a goal `WP E G r pc f C Q`. Memory is a list `G` of
   segments (image data, stack, one per region) with contents `C`, each a base with the stores on top.
2. `Rules.lean`: one lemma per instruction form about `WP`, proved once from the machine model.
3. `Exec.lean`, `Drive.lean`: a tactic that applies the lemmas from the entry to the return address. It keeps values in a
   linear normal form, shows each access to be inside a segment with `omega`, and splits the path at a condition that the
   facts don't decide. A loop with a literal number of iterations is unrolled, and so is any loop that `LoopTac.lean` (below) can't summarise. What the
   conditions of a loop say about its counter is kept as one lower and one upper bound. After a split, each path is a theorem of its own.
   Registers are 64-bit words. A 32-bit result is `x.setWidth 64`, and the unknown bits above a small argument stay a variable of their own.
4. `Main.lean`: at the return address, the remaining goals are about values and lists. They are closed by unfolding
   the contract, linear arithmetic, bit by bit comparison, truth tables, or enumeration.
5. `Truth.lean`, `TruthTac.lean`: goals and conditions on at most 24 input bits are checked for all inputs at once. A
   truth table is one number with a bit per input, so the kernel's built-in arithmetic does the work. Tables in the image, shifts, sums and
   comparisons are covered, and facts such as `n ≤ 32` reduce the bits of an input.
6. `Floor.lean`: sums, products, quotients and remainders by constants in one normal form over the integers. Carries
   become quotients, a multiplication by a rounded inverse becomes a division, so arithmetic on 64 or 128 bits in words is compared
   with one number. Divisibility tests that a compiler wrote as a product, a rotation and a comparison become `x % d = 0`.
7. `Wire.lean`: results that only move bits around (bit fields, byte swaps, rotations, joined loads and stores) have one normal form, a list of
   fields. Two such terms are compared bit by bit by evaluation.
8. `Refute.lean`: `refute_contract` looks for an input at the edges of the parameter types on which the code violates the
   contract and proves `¬ MeetsContract ..` by running it in the kernel.
9. `Chunks.lean`: `refute_contract_with` takes a given input. Every 250 steps the state is written out as numbers and a list of the bytes
   written, and each piece is a lemma of its own, with every instruction decoded once. A run of 9,564 steps takes 2 minutes.
10. `Loop.lean`, `LoopTac.lean`: loops whose number of iterations is an unknown word. The only induction is the lemma `count_up`: if one iteration
   leads from index `i` to `i + 1` or out of the loop, for every `i`, then the state at the start is fine. That `i + 1` doesn't wrap is
   proved in the iteration, so the loop also ends. Trial runs of one iteration, which are thrown away, suggest what to claim at the head of
   the loop: registers that grow by a constant per iteration, as 64-bit words or in their lower part with 0 or anything above it, other registers that can hold
   anything, at most one store per segment and iteration, each next to the last one, and bounds on `i` read off the condition to stay in the
   loop. `fill off n g f` describes what such a loop has stored: `n` bytes from `off` on are a function `g` of the index, the others are as before.
   If a bound is missing and a register that the loop changes holds a shift by an unknown small word, the path is split on that word first (`wipe_front`).
   That does not look at a limit that stays fixed in the loop, and if the count is a literal after the split, the loop is unrolled like any other
   literal count: a count of `512 << k` runs into the time limit either way. If an address in the loop depends on an open condition, the path is split on that.
   A trial run is only a guess: the claims are proved with the lemmas of `Loop.lean`, and the kernel checks them. The rule is the
   last resort: loops are unrolled first. The proof starts again with summaries if that fails and the image has a loop of this shape, or as soon as a path comes back to a
   loop whose exit was open, that has a summary, and nothing bounds the iterations by 64, multiplied over such loops of the path. A later loop whose count is a literal on each path counts too (`LoopLater.lean`): a path that
   has unrolled a loop with a summary counts how often it comes to the head of each later loop, and when the bound of the loops before times these turns passes 64 and
   the later loop has a summary as well, the proof starts again with summaries (two copies over one length are of this kind: `relay_bytes`). If that run fails
   and nothing else had asked for it, a third run unrolls as before this rule (`spread_bytes`, whose second loop stores words). All tries are inside the same time limit. The last message of the proof counts the summaries that it used.

Nothing in the rules or tactics names a function. If a step has no rule or a goal stays open, there is no theorem, and
the tool reports the cause.

## Results

`evidence/proofs-dev.json` has the label, claim, time, memory, axioms or cause for each of the 50 development functions, with the hashes of ELF, signature and contract, the commits of prover and runner, and the limits. Labels are `unconditional` (proved, and
not empty), `start-data` (proved from the start data of the whole image, see above), `conditional` (proved under another premise about the image's data; not counted), `contradicted` (the negation is proved: the code disagrees with its documentation) and `inconclusive`. Counts are in
its `totals`.

```sh
export CC2LEAN_COHORT=/path/to/cohort/dev-v1 CC2LEAN_SRC=/path/to/sources ARM2LEAN_WORK=/path/to/work
python3 bench/run.py              # builds and imports the images
python3 bench/prove.py            # proves; --new keeps rows with the same inputs, prover and runner, so it resumes a stopped run
```

The limits are 2 cores, 6 GB and 5 minutes per function. Every 50 ms the resident memory of the whole process tree is added up, and a
function above the limit is stopped with the cause `memory limit`. Proof, witness and search for a counterexample are inside the 5 minutes. The
judge's second look at a finished theorem is not: its time is in the rows as `check_seconds`. Import and the compiling of image and contract
aren't counted here either; they take a few seconds.

**Another cohort or side.** `CC2LEAN_SIDE` names the side: the list `<side>.json` and the folder `contracts/<side>/` of the cohort. Function
names can be anything. The first `bench/run.py` makes the manifest of a side that was never built. `ARM2LEAN_EVIDENCE` puts the results into
another folder. For a side other than `dev`, results, manifest and output hold ids, numbers, hashes and general causes: no names of symbols, projects or
macros, no messages of compilers, no contract text. All of that stays in `ARM2LEAN_WORK`. If something fails for one function, that is
the cause of its row, and the run goes on.

**Counterexamples.** For a function without a proof the tool tries inputs at the edges of the types. `CC2LEAN_COUNTEREXAMPLES` names a file with
inputs written by hand; like the contracts it is not in this repository.

## Limits

- A loop with an unknown number of iterations has a summary if its registers and stores have the shape described above, it stays inside a
  stretch of at most 64 instructions, calls nothing, leaves the exclusive monitor alone, and is left by a comparison that is linear in the index.
  Fills, copies and bytewise changes in place are of this kind (`number_bytes`, `take_inverted`, `keep_bits`, for buffers of any length). There is no summary for a
  value that is built up over the iterations (a sum, a checksum), for a loop that data ends, except a search for the first 0 of a string whose length the contract states with `List.idxOf`, for several stores to one
  segment in one iteration (STP too), or for a load of what the same loop has stored. A contract about stored values wider than a byte was not tried.
- Loops without a summary need a bound that follows from the contract and are unrolled, one path per count. Several consecutive ones with
  independent counts up to 64 or more exceed the 5 minutes.
- A result that depends on more than 24 input bits through a table or a mix of sums and bit operations stays open.
- Tables at an index that isn't bounded, for example by a first table, are not supported.
- Linked data in a region (trees, reference counts) is only followed as far as the facts give literal offsets.
- Atomics: `LDAR`, `STLR`, and `STXR` to the address of the load-exclusive before it. The address must be shown to be a multiple of the
  size, and the call contract promises no alignment for a region, so there only byte accesses work. No rule for `LDXP` and `STXP`.
- No indirect call through a pointer that isn't known.
- What the theorem assumes about hardware and callers is listed in [cohort.md](cohort.md#the-call-contract).
