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
  ELF has no usable list (a thread-local, unloaded or overlapping writable section, see `with_local.c`), the small theorems ran out of time, or Lean refused
  the witness for another reason (that would be a fault of the tool, and the row says so instead of "no input").
- An ELF without a usable list is not refused. The importer writes a note with the reason in place of the list, the second reader accepts exactly that
  note, and only if it finds no list itself, and the claims are tried as for any image: `unconditional` stays possible, `start-data` is not.
- Rows with `start-data` or `conditional` record in `any_data` why the stronger claim was not proved. A limit there means that nobody knows
  whether it holds.

**Order of the two claims.** The stronger claim comes first (`prove_contract_early`). If unrolling its loops (10.) fails and has read a byte of writable data as
the call finds it, an unknown byte in that claim, its run with loop summaries waits. `MeetsContract` is tried next, then the small theorems for its label, and
then the stronger claim once more, with summaries from the start (`prove_contract_summaries`) and the time that is left; the row has the seconds of that last attempt
as `upgrade_seconds`. It is the same run for a stronger claim, so it is not started if less time is left than that run took for `MeetsContract` (`upgrade_needs`): then
`upgrade_seconds` is 0, and the stronger claim has failed without summaries and had no time with them. Unrolling is never put off: if the rule for later loops (10.) has stopped the
first run, a second one unrolls without that rule before the summaries wait (`note_bytes`). A first attempt that reads no start data, or that needs no summaries, has the
same runs as `prove_contract`.

The summaries wait only where unrolling has failed. If the first run was stopped because a loop has a summary and no small bound on its iterations (10.), nothing
has failed yet and the stronger claim needs its summaries in any case: they follow at once in the same attempt, as in `prove_contract`, and `MeetsContract` comes only if they
fail (`veil_third`). In `veil_peek` unrolling does fail, at a goal about a short buffer, so its summaries wait.

What this order costs: a stronger claim that reads start data, whose loops all have small bounds or literal counts, that unrolling doesn't prove and summaries do. Then a run of about
the same length for `MeetsContract` comes first, so at most about half of the 285 s (300 s less the 15 s kept back) is left: a run with summaries of more than about 140 s, less when
unrolling took long before it failed, is not finished for the stronger claim. The label is then `start-data` where it could have been `unconditional`; `upgrade_needs` above the time
that was left shows such a row. If the attempt at `MeetsContract` fails, the stronger claim still gets its summaries in the time that is left; if it runs into the time limit, no time is
left and neither claim is proved, also where the summaries would have proved the stronger one. No development function that was proved before is of this kind.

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
python3 examples/functions/run.py                    # all 44 example functions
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
   literal count, or summarised from 32 iterations on if the first run failed: counts of 300 or `512 << k` still ran into the time limit. If an address in the loop depends on an open condition, the path is split on that.
   A trial run is only a guess: the claims are proved with the lemmas of `Loop.lean`, and the kernel checks them. The rule is the
   last resort: loops are unrolled first. The proof starts again with summaries if that fails and the image has a loop of this shape, or as soon as a path comes back to a
   loop whose exit was open, that has a summary, and nothing bounds the iterations by 64, multiplied over such loops of the path. A later loop whose count is a literal on each path counts too (`LoopLater.lean`): a path that
   has unrolled a loop with a summary counts how often it comes to the head of each later loop, and when the bound of the loops before times these turns passes 64 and
   the later loop has a summary as well, the proof starts again with summaries (two copies over one length are of this kind: `relay_bytes`). If that run fails
   and this rule had asked for one, a third run unrolls as before this rule, in the time that is left (`spread_bytes`, whose second loop stores words). All tries are inside the same time limit. The last message of the proof counts the summaries of the
   run that gave the proof (0 if it unrolled) and the trial runs of all its runs. In
   the run with summaries, long proofs by linear arithmetic become lemmas of their own: the kernel can take forever to compare two copies of one.
   There the kernel also works beside the search: each finished path goes at once to a task that checks its theorems one after another (`Chain` in
   `Main.lean`), before new paths start, and the theorems of one path share their equal parts. The run ends in the environment that this task has built. A
   proof that the kernel refuses is a failure of this run, and what comes after a failed run follows. A run without summaries keeps the kernel's work to the
   end, because it may be given up.

11. `Blocks.lean` and the block rule in `TruthTac.lean` (`blockVals`): a value read from a constant table at an index of many bits, with or
   without a first table (`leaf[root[x >> 6] * 80 + (x & 63)]`, or one table of 16384 entries at a 14-bit index). The truth table of such a value is
   not built entry by entry. The inputs are cut into blocks of `2 ^ o` consecutive values. Inside a block the index runs through consecutive
   entries, so the block of the truth table is a stretch of the table's bit planes, and the kernel compares stretches (`TV.blk`): one pass over
   the entries to check the planes, one pass over the blocks. What it needs: one input word; the index is `q + S * (base + low bits)`, where `base`
   depends on the high bits only, through a first table or directly (both are guessed from the terms and proved by linear arithmetic over the
   equations of the terms, after every remainder that changes nothing is said to change nothing: `modFree`); what is done with the entry afterwards (more reads, sums, bit fields) is a function of the index alone.
   The bytes of each table are one number (`Packed`), a read is a shift and a mask (`rdT`), because a read through the image's list of blocks
   costs the kernel thousands of steps. The kernel keeps every number of one check until the check ends, so entries (512 at a time), blocks (128)
   and the comparisons of a goal over more than 20 input bits are theorems of their own. Facts of the context about values read from the image are
   left out of such a goal: they follow from the image.
   Around it: a value read from a table is at most the table's largest entry (`packed_le`, in stretches of 1024 entries), which bounds the index
   into the next table; a table inside one piece of the image needs no enumeration to be in the image (`codeHas_tab`); the index of a long table is
   bounded from the bounds of its parts, one lemma per operation (`numberUpper`); a fact about a shifted word
   (`x >>> 16 ≤ 16`, `x >>> 14 = 0`) bounds the word; signed comparisons with a literal are read by the truth tables.
   A contract is also evaluated as it stands by bounds (`bProp`, `bBool`, `bNat`): comparisons of a number with literals are decided when its
   proved bounds lie on one side of the literal, an `if` is followed when its condition is decided or when both cases give the same value, a list is
   gone through one element at a time. This closes the goal for inputs beyond every range that a contract lists, without any table of inputs.
   For a load the order is: linear arithmetic bounds the index; if not, a small input in the address is split into its values, or the facts exclude
   the path; only if none of that helps is the step run again with the bounds from the parts of the index and from the entries of tables
   (`tabLong`). A trial run of a loop does the same without a split: a second plan, unless a word from before the loop in that address is below 72.
   Examples: `shade_of` (a table of 16384 entries), `tier_of` (two stages, the first entry times the piece length), `grade_of` (a signed argument and thresholds).
   `A64SYNC=1` with `A64LOG` logs the kernel's time for each of these theorems.
12. `Cells.lean`, `LoopCell.lean`: a second shape for step 10, tried where that one finds no plan: loops that keep their counter in memory and
   wait until it meets a value (`dim_lamp`). Each iteration stores once to the same literal place of a segment, a byte or a 32-bit word, and the stored
   value is linear in the index. The state at the head is the contents before the loop with one such store on top. The bound comes from the
   condition to stay in the loop, "the counter is not `y`", also where only the low bits are compared, with a number beside it where the facts
   give one. The same induction proves that the counter meets `y`, so the loop ends. A loop has no summary of this shape if the bound is not kept (a step of 2, for
   example), if there is a second store to the segment in an iteration, or if the end changes; `tests/fixtures/meters` has such loops. A loop whose code moves a store
   from one iteration to the next is not even tried. A counter whose value
   before the loop is unknown (an input, or a byte that the contract leaves open) gets no summary either: the start has to be a literal, given
   by the code or by an equation of the byte in the contract (`level == 255` in `dim_lamp`). A bound of at most 64 iterations never starts
   the run with summaries for this shape. In a run with summaries that a counter in memory started, the other loops with at most 64 iterations are unrolled. In
   one that the first shape started, a loop with a counter in memory gets a summary whatever its bound is, where it was unrolled before there was this shape.
   If an attempt that used this shape fails, the goal may be one that only known counts settle (`tests/fixtures/pumps`: a quotient by the count). Then the
   whole sequence of step 10 follows once more without this shape: unrolling, the summaries of the first shape, and the rest, also where summaries
   are put off or come first, and all in the time that is left.

13. `Runs.lean`: a contract that gives a number by a sorted list of runs `(first input, value)`, however long. The fold over the runs is a step
   function, and on the inputs of one run every bit plane of the table is constant. That is what the kernel checks (`runsOk`: one shift and one mask for each run and
   plane, 128 runs at a time, on a slice of the planes), together with the order of the starts. No comparison gets a truth table. The file knows nothing
   of the machine or of an image. Spellings that are read (`runsTerm?`): `foldl` whose step keeps the value or takes that of the run, by `start ≤ x`, `x < start` and the like, written in place or as
   a function of its own; a fold over a list of lists; `((runs.reverse.find? fun r => decide (r.1 ≤ x)).map value).getD d`. The element type is free: start and value are functions of it.
   At the return address three steps go with it. They are used only if the contract's definitions hold lists of 256 elements or more in all, and then
   *before* the general simplification, which would unfold those lists into one term:
   - `decidedCases`: a result that is one list for some inputs and another one for the rest becomes the case that the facts decide.
   - `boundsProve`: the numbers that the contract computes are evaluated by bounds, also a fold over runs when no run starts between the bounds (`RunsBetw`). For inputs past the last run.
   - `cutProve`: all that the result has from the input comes through one value `R` of a table, and the contract computes a number `u` that agrees with `R` on 64 inputs. Then
     `R = u` and `R < n` are proved for all inputs by truth tables (11. for `R`, the runs for `u`), and the goal is left with one number below `n`, which the
     kernel tries in turn. What the result makes of `R` and the contract of `u` (names, digits, a list of bytes) doesn't meet the input at all.
   Around it: the largest entry of a table of records at the one field that the index reaches (`packed_le_step`, tried after the bound over all entries), bounds through
   a conditional value such as a sign extension (`ub_ite`), an index that the compiler wrote with `or` as the sum it is (`or_eq_sum`), and a table whose last block is only partly in the image.
   Examples: `tier_small` (300 runs, a bit field of a record, runs looked for from the end), `tier_staged` (1500 runs, two stages), `layer_weight` (400 runs, a number computed from the value and stored in a region), `stop_fare`
   (a signed field of a record as the index of the next table, no list).
14. `Rounds.lean`, `RoundsTac.lean`: contracts that walk through rounds. Such a contract says by a recursive definition what a loop does (a state, a step, a test
   whether to go on), and its precondition often is the only place that bounds the number of rounds. Unfolded, all rounds are one nested term. As a fact for linear
   arithmetic that term alone used up the memory limit, at the first condition the code asked. The run by rounds keeps the precondition folded and evaluates the contract from the
   outside in, as far as a path has come: a conditional between cases, or an `or` in front of later rounds, is decided by the facts of the path or stays whole, so later rounds are never
   unfolded. At the head of a loop and before each branch, every computed value gets a name, in registers and in memory, so a round is written with the names of the round before. A number that
   the contract computes is replaced by the word of the code with the same value on eight made-up inputs. That is a guess; it is proved as a closed theorem about one round (`∀ h v n, n = h + v + c → (h + v + c) % 2 ^ 32 = n`),
   which later rounds use again where they have the same form. A condition that only selects a value (a carry, `csel`) stays a value, so there is one path for each number of rounds.
   Before each branch the premise is evaluated as far as the facts go. When it speaks of no later round any more, it is a fact like any other and says how the last test ends, or it is `False`.
   At the return address the postcondition is evaluated in the same way, and what is left speaks of the last round only. A test of up to eight bits by a mask and a contract that asks for these bits one at a time are
   read as the same facts. `Rounds.lean` knows nothing of the machine.
   This run is a fallback for one kind of function, read off the contract and the image: the precondition uses a recursive definition, and the image has a loop. `tools/prove` first tries such a
   function like every other, but that process ends after 40 s, at 3000 MB, or as soon as the proof fails (`a64.limit`). If there is no proof then, the run by rounds follows in a process of its own, for 90 s (`prove_contract_rounds`).
   If that gives none and the first try was ended by its limit, the function is tried like every other again, in the time that is left: at least 155 of the 285 s (300 s less the 15 s kept back). Separate
   processes, because Lean's linear arithmetic never looks at an interrupt and a stopped run would keep its memory. The messages say which way it went, and the row has the seconds of the run by rounds as `rounds_seconds`. All
   other functions have no such limit and run as before. Without `tools/prove`, the tactic `prove_contract` has no limit and doesn't try rounds. Examples: `tile_square`, `scarf_rows`, `pond_days`, `ball_drop`, `echo_count` (by rounds), `ctl_peel`, `ctl_coins`, `first_used`, `halvings`,
   `low_ones` (same kind, proved without).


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
  value that is built up over the iterations (a sum, a checksum), for a loop that data ends, except a search for the first byte of a kind whose place the contract states with `List.idxOf` (a terminator is one case, `find_first` another), for several stores to one
  segment in one iteration (STP too), or for a load of what the same loop has stored. A contract about stored values wider than a byte was not tried.
- Loops without a summary need a bound that follows from the contract and are unrolled, one path per count. Several consecutive ones with
  independent counts up to 64 or more exceed the 5 minutes.
- A result that depends on more than 24 input bits through a table or a mix of sums and bit operations stays open.
- Tables at an index of more than 12 bits need the block rule: one input word of at most 22 bits after the facts, an index that is linear in the low
  bits and in the entry of at most one first table, strides that divide, tables inside one piece of the image. A table at an index that mixes two
  inputs, three stages with low bits at each stage, or a first table that holds byte offsets which the entry size doesn't divide are not covered.
- A contract that lists ranges with `List.any`, or runs in a spelling that 13. doesn't read (a recursive function over the list, a signed argument hidden in a function of the contract's own, an index from `countP`), costs one truth
  table per comparison (262 KB each at 21 input bits); several thousand don't fit into the memory limit. A few hundred do (about 470 ranges over 21 bits: 60 s, 2.6 GB).
- Sorted runs need the input word itself as the argument of the fold, not a part of it, and all starts within the input's range after the facts; other folds are read
  as one comparison per run, as before (`tests/fixtures/runs/seat_zone`). Two shapes are not covered:
  a table with one entry for several inputs (`t[x >> 3]`) against runs over `x`, since the table's index must run with the low bits of the input (11.); and a result made
  from the table's value *and* from other bits of the input, since the step to one number needs a value that equals a number of the contract and a result that has nothing else
  from the input. `tests/fixtures/runs/valve_frame` has both and is a test that expects `inconclusive`.
- The evaluation of a contract by bounds knows comparisons of numbers with literals, Boolean structure, `if`, `==` of numbers and `List.any`;
  other shapes are unfolded a step at a time and stay open if that doesn't lead to these.
- A contract that walks through rounds: the numbers that it computes must be values of words that the code holds (up to 64 bits). A state of 128 bits that the contract
  keeps as one number is not split into two words. A condition is decided by the facts about the names in it and, if that is not enough, by what these names stand for, one step back and no further.
  A round with branches of its own multiplies the paths, unless the compiler made them `csel`.
  At most 64 rounds. What the order costs a function with a recursive precondition and a loop: if rounds don't prove it and it needs more than 40 s without them, up to 130 s are gone
  before that proof starts again, so one of more than about 155 s is lost.
  If the image has writable data, the claim for any start data and the claim with the start data each take these steps, and what is put off to a last attempt gets what is left.
- Linked data in a region (trees, reference counts) is only followed as far as the facts give literal offsets.
- Atomics: `LDAR`, `STLR`, and `STXR` to the address of the load-exclusive before it. The address must be shown to be a multiple of the
  size, and the call contract promises no alignment for a region, so there only byte accesses work. No rule for `LDXP` and `STXP`.
- No indirect call through a pointer that isn't known.
- What the theorem assumes about hardware and callers is listed in [cohort.md](cohort.md#the-call-contract).
