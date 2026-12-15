# Checking the weighted intersection proof

Start with [`WMI.deterministic_word_ram`](../WMI/DeterministicWordRAM.lean)
and [`WMI.Contract.EpsilonUniform`](../WMI/Contract.lean). For the exact
statement and a fresh kernel replay use **`bash replay.sh --release`**.
The development commands alone do not check that statement.

## What is being claimed?

Fix a finite field by giving a bijection from the field to `Fin q`. Fix a
weight-bound degree *d* and a positive real *ε*. **Before** the dimensions
and the input are known, one finite instruction list and two positive integer
constants are fixed. For every valid pair of full-row-rank matrices of
size *r* by *n*, with 1 ≤ *r* ≤ *n* and signed weights of magnitude at most
(*n* + 2)^*d*, the program must:

1. Start at PC zero with zero registers and only the specified input in
   memory. Dimensions, signed weights and both matrices are explicitly
   encoded. The field is common to both matrices. The separate full-rank
   witnesses are hypotheses about the matrices, not inputs to the machine.
2. Use legal code, addresses and values at the fixed logarithmic width.
   End in a successful execution of the
   [flat interpreter](../WMI/Compiler.lean). Its fuel counts instructions,
   including control flow and the halt. The [ISA](../WMI/Machine.lean)
   contains scalar operations, not a matrix or optimization oracle.
3. Return original labels forming a maximum-weight common basis, or a
   correct infeasibility tag. A basis is certified by two nonzero
   determinants; this is **not** a variable-cardinality objective.
4. Use at most *C n r*^(3/2 + ε) instructions in that **same run**, even
   for very wide inputs. When *n* is proportional to *r*, this gives
   exponent 5/2 + ε, not an exact exponent of 5/2.

The paper draft uses *n*^*d*; the formal target allows the slightly larger
(*n* + 2)^*d*. These versions both express polynomially bounded weights.
This project is about **intersection**, not the separate paired-column
parity theorem. A scalar executable, a conditional cost inequality and a
terminal certificate, even taken together, do not witness the program.

## Reproducing the checks

Use a trusted source checkout on a system with Bash, Python 3.10+ and the
[pinned Lean toolchain](../lean-toolchain). The [Lake manifest](../lake-manifest.json)
pins the dependencies. To use a preinstalled toolchain without elan, set
`WMI_LEAN_BIN` to its absolute `bin` directory before running the scripts.
Lake may fetch dependencies on a new checkout.

```sh
# Optional: get cached dependency objects instead of compiling mathlib locally.
lake exe cache get
bash replay.sh --release
```

Every replay builds with `lake --rehash build`, re-elaborates the entry
file with warnings as errors, checks the imported project declarations and
checks the kernel proofs. The plain `bash replay.sh` development command
runs `leanchecker` on WMI modules in pairs to limit peak memory. The umbrella
file must contain only imports and comments. [The audit](../scripts/Audit.lean) rejects project
axioms and dependencies outside `propext`, `Classical.choice` and
`Quot.sound`. The script compares the resolved project import closure with
`WMI.lean` and every `WMI/**/*.lean` source, so a file omitted from the
entry imports cannot silently pass. Vendored OAI modules are checked the same way. Generated declarations are included in
the counts. Files under `tests/` are not proof inputs.

`--fresh` and `--release` substitute a single full replay from an empty Lean kernel for
the project-only replay, including all imports as well as the project. This is Lean's own replay tool, not a second implementation of the
kernel and not a clean source build. For a clean reproduction, use a new
checkout with no existing project build products, and run the same commands.

## Release gate

The maintainer freezes the reviewed proof inputs *once*, then checks them.
A reviewer should use the distributed digest file, not regenerate it.

```sh
# Maintainer only; do not overwrite a supplied release manifest.
bash replay.sh --manifest > sources.sha256
# Reviewer or maintainer:
bash replay.sh --release
```

`--release` requires the checksum inventory, the development checks, the
[closed statement check](../scripts/Release.lean.in) and a fresh replay.
The statement check asks Lean for a project theorem named
`WMI.deterministic_word_ram` and checks its type both by name and with the
time bound, quantifier order and input promises expanded. A solver supplied
as an assumption, an additional aspect-ratio hypothesis or a special-case
proof does not suffice. The template is passed to Lean on standard input;
it is not a stub in the development proof tree. A missing release theorem
or missing manifest is an expected failure during development.

The manifest covers proof sources, the release check, replay scripts, Lake
configuration and toolchain pin, **not** independently acquired dependencies
or documentation. It detects drift, not malicious changes to both the files
and their inventory. The semantic meaning of the field encoding, ISA, input
and output, and time model still requires human review.

## Tensor provenance and scope of local charges

The [vendored sources](../OAI/LinearAlgebra/MatrixExponent/Integral/UpperBound.lean)
are the transitive OAI import closure of `Integral.witness` (189 modules).
These files are unmodified copies from the
[parity distribution](https://github.com/tomabou/weighted-linear-matroid-parity/tree/efff007da34a149359b557cfe18f01ed099141c6/word-ram/Lean/OAI),
not a dependency on any parity result. Their [origin record](../LICENSES/OAI-ORIGIN)
identifies upstream snapshot `0a7d702ba75db81ba09de7600adeefcd637588c1`.
The [Apache-2.0 license](../LICENSES/OAI-Apache-2.0.txt) accompanies this
tree. The vendor library retains its own build options; warnings remain
errors in WMI. The manifest includes the vendor source and both notices.

[TensorSeeds](../WMI/TensorSeeds.lean) obtains the two finite rank tables as
coefficient identities over the integers and specializes them to any field.
[TensorGrowth](../WMI/TensorGrowth.lean) bounds an explicit recurrence for
the scalar arithmetic of the recursive block algorithm, including padding.
[PackedDrive](../WMI/PackedDrive.lean) constructs the recursive tape on the
machine, from row-major packed inputs with literal and arena registers.
[PackedBilling](../WMI/PackedBilling.lean) accounts for the transfer and
execution of this tape. For seed dimensions $i,j,k$, rank $r_0$ and depth
$h$, the record count is at most $5W$ where $W$ is the scalar recurrence.
The instruction count is at most
$(900+12(i+j+k)+5(13+4q+12q^2))(W+(h+1)^2r_0^h)$, with $q$ symbols in
the codec. This rank parameter is local to the tensor and is not the rank
of the original matroids. [ReindexCost](../WMI/PackedReindexCost.lean)
explains why the depth factor fits in the exponent margin. The [callable wrapper](../WMI/PackedDispatch.lean)
writes its own field literals. It reads the two matrices as q-word
one-hot packets at offsets relative to register 255, then returns the
physical base and row stride in registers 149 and 150. The relocation
step uses 254 as a temporary and charges at most twice the original clock.
The wrapper leaves registers 139 through 253 (except 149 and 150) and
register 255 unchanged. The memory frame concerns equality between entry
and return, not non-access at intermediate instructions.

[FlushCost.charged](../WMI/PivotFlushCost.lean) covers the full panel loop
for a resident packed dictionary with $n$ columns, $r$ rows and $k$
pending rank-one corrections. With $q$ symbols each panel costs at most
the following number of instructions, including outer dispatch:

* gather and stage the factors: $20+28+9(r+k)+7q(rk+kr)$;
* generate and run the padded product: at most
  $\lceil T(r+1)^{2+\eta/2}\rceil$ for a fixed $T$;
* patch the destination: $3+(9+(14+11q+12q^2)r)r$.

The extent is $r+1$, so even for perfect-square ranks the legal
inner dimension includes $k=\lfloor\sqrt r\rfloor+1$. Each panel
covers at most $r$ packets; the total includes five further instructions
for loop initialization, its terminating check, reset and halt. For
$1\le r\le n$ and $1\le L\le 1+\lfloor\log_2(n+2)\rfloor$ active lanes,
the bound is $O_{F,\eta}(n r^{1+\eta}/L)$. This counts the movement of
packed factors into scratch, but not maintaining the factors during each
preceding exchange.

## From local results to the public theorem

The end-to-end proof goes through
[`Axis.assembled`](../WMI/PivotAxisBridge.lean). It specializes the
[guarded program](../WMI/CostRankPolyFrame.lean) with two kernel families:
[`Axis.native_family`](../WMI/PivotAxisFamily.lean) handles ordinary
higher ranks and [`compact_wired`](../WMI/CostReducedWired.lean) handles
the ground retained by the wide-input reduction. Both use the width of
the full guarded code. Rank one follows the separate direct scan in
[RankOneAt](../WMI/RankOneAt.lean). The field, weight exponent and slack
are fixed before all choices of dimensions.

The table describes **individual lemmas** and earlier interfaces. The
last column is not a list of outstanding assumptions of the public
theorem. In particular, the conditional `Cost.Unified` theorem is not
the release entry point.

| Result | What this lemma guarantees | What this lemma alone does not supply |
|---|---|---|
| [RankOne.rank_one](../WMI/RankOne.lean) | From cold memory to an answer for every rank-one input in at most 32*n* + 9 instructions, including halt. | Any higher rank. |
| [RankMachine.sorted_run](../WMI/RankMachine.lean) | An in-place scan of *m* sorted keys returns equal ranks for tied values in exactly 11*m* + 6 instructions. | Sorting and scattering the ranks back to endpoint labels. |
| [Packed.Kernel.image_kernels](../WMI/PackedImages.lean) | The fixed interpreter runs both fast rectangular families for every positive outer size, on explicit data images, with logarithmic words. | Generating the gate tape and arranging every packet from the original input within the same budget. |
| [Packed.RowMajor.raw_run](../WMI/PackedRaw.lean) | From scalar rows and the specified register and tape layout, a single compiled call packs both operands and runs the gates, including halt. | Constructing the tape, deriving every call from the solver, or extracting and routing all of its output cells. |
| [GX.Net.Priority.next_success](../WMI/GXProgress.lean) | Under the stated prices, exhaustion, deficit and priority hypotheses, a distance update yields a winning fresh search. | All-phase termination by this lemma alone; see the semantic solver below. |
| [Packed.Packet.accelerated](../WMI/PackedUniform.lean) | A fixed program on logarithmic words computes addresses, packs both operands and runs both rectangular families on explicit packet images. It charges for reading every scalar input and placing outputs in the last *p w* wires in row-major order. | Generating the tape and mapping the output wires back to the running solver. The packet image is not the original instance. |
| [Packed.Form.launch_run](../WMI/PackedLinear.lean) | A fixed coefficient list and runtime vector length generate and execute both streams of a vector dot product from numeric cursors; no gate tape is assumed. | The recursion and addressing for an entire fast matrix product. |
| [Packed.Transfer.exec_all](../WMI/PackedDrive.lean) | One machine command computes a full padded product of row-major packed operands, including the generation of the arithmetic tape and the input and output permutations. | Supplying packed data from the live solver and using the result inside its next transition. |
| [GX.Solver.solve](../WMI/GXSolver.lean) | All signed-weight scales of the semantic solver reach a correct answer, with at most $2r$ logical epochs per scale. | The RAM implementation, including paid traversal of effective, rather than repeatedly exhausted, search roots. |
| [GX.Solver.charge](../WMI/GXBilled.lean) | Every admissible input has a successful semantic trace and an aligned ledger of abstract charges for that same trace. | Implementation of the measured routines within those charges; in particular an abstract distance update is not a timed shortest-path routine. |
| [Packed.DriveWidth.row_major](../WMI/PackedDriveWidth.lean) | The compiled packed-input wrapper computes depth, workspace and tape from register data. Its width is logarithmic for the stated extent and bank bounds. | Populating each call from the actual solver memory and consuming its output in the updates. |
| [Packed.Call.accelerated](../WMI/PackedDispatch.lean) | Actual padded row-major matrix products with a caller-selected arena, initialized constants and a returned pointer and stride. | Converting the original problem into the required operand planes. |
| [PivotCache.SlotsInit.compiled](../WMI/PivotOpen.lean) | Cold input to the first-scale state, paired scalar and resident packed images and the two permutations, both directions. | A prepared feed and callback for the next live search. |
| [PivotCache.PackedMove.compiled](../WMI/PivotPackedMove.lean) | One accepted numerical exchange, including both updated factors and slot-map writes. | The paired queue controller is covered separately below. |
| [PivotCache.Bank.pivot_exec](../WMI/PivotBankPivot.lean) | Restore, pivot and save one bank, framing the other under the specified disjointness conditions. | Threshold scheduling is in the queue controller; epoch boundaries are scheduled separately. |
| [PivotCache.FlushCost.charged](../WMI/PivotFlushCost.lean) | A complete charged flush from a resident packed baseline and two packed factor arrays. Every panel is computed and applied by the same bytecode. | The epoch-boundary controller, apart from capacity-triggered flushes. |
| [PivotCache.Twin.compiled](../WMI/PivotTwinBill.lean) | One successful live search, parsing, both numerical move streams, label writes, capacity checks and eager flushes. The compiled clock carries each bank's old history length and includes the halt. | The live `Feed` and `Engine`, the semantic transition and its aligned resident state. No next-epoch prices are written here. |
| [PivotCache.Twin.restart](../WMI/PivotTwinDriver.lean) | The same code on a miss, with an explicit failure flag and cursor reset; both dictionaries remain aligned. | Physically processing the price and priority changes. |
| [GX.Net.Priority.Stage.csr_program](../WMI/SearchCSRBridge.lean) | The controller obtains the search events from actual compressed rows, not a supplied event list. | Construction and charging of those ordered rows. |
| [TensorPrune.SortedInput.compiled](../WMI/TensorSortedInput.lean) | From the prepared image, stable radix sorting, geometry, packing, and all tensor rows on active lanes for the wide branch. | An independent profile and the compressed instance. |
| [Cost.Summary.semantic_word_uniform](../WMI/CostSafeAll.lean) | The exact abstract result, event ledger and polynomial bounds on actual semantic trace values in all aspect regimes. | The instruction count for the three remaining local commands. |
| [PivotCache.Rebase.Services.kernel](../WMI/PivotRebaseServices.lean) | Cold/warm choice, deficit loop, dual flush, report, reset, counter spill and restoration. The [signed headroom](../WMI/PivotRebaseSafety.lean) is proved locally, including the next digit. | Support installation, search, physical key updates, and their instruction charges. |
| [PivotCache.Twin.Journal.actual](../WMI/PivotTwinTrial.lean) | Stages the live seed scan, capped retries and a located counted return tape. | A concrete `Launch`, including assembly of all trial inputs. |
| [PivotCache.Rebase.Resume.patch](../WMI/PivotPatchSuccess.lean) | Price and priority update on a successful numerical response, including raw stack recovery. | Producing the response and scheduling the next call; a failed search uses a different routine. |
| [Cost.ProfileDriver.Groups.unified_producer](../WMI/CostProfileGroupUnified.lean) | One profile-producing command for all sufficiently wide inputs, at the dispatcher’s actual width. The coefficient and cutoff depend only on the fixed parameters. | Construct the subsequent reduced-instance solver and choose the common program constants. |
| [Cost.WideOuter.Located.handoff](../WMI/CostWideLocated.lean) | Both actual pointers and the counted array order, through gather and counter start. [Interface notes](scale-interface.md). | Implementing the compressed scale at these locations. |
| [Cost.Unified.conditional_wordRAM](../WMI/CostUnified.lean) | A guarded fixed-width outer program meets the full target if its three local commands satisfy `Conditions`. | Combine the verified producer with concrete witnesses for `Outer.Kernel` and `WideOuter.Located.Kernel` at the same width. |
| [Cost.Summary.normalized](../WMI/CostSummary.lean) | For a completed record of priced rounds, the output is correct and its specified event charges have the target bound. | An execution realizing those charges on the scalar RAM. |

The public statement requires **one witness**, not a conjunction of separate
existence claims. Its code must run from the original header and matrices,
maintain the promised search and price invariants, pay for the operations
that create its tables, and return precisely the output for which the clock
is bounded. Separate proofs of time and correctness can be reconciled by
[run_unique](../WMI/Compiler.lean) only for the same bytecode, word width,
initial state and starting PC.
