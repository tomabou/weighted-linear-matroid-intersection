# Exact weighted linear matroid intersection with a verified Word-RAM bound

## Abstract

For two linear matroids represented over the same fixed finite field,
we give a fixed deterministic Word-RAM program that finds a maximum-weight
common basis or correctly reports infeasibility. With ground size $N$,
rank $r$, and signed integer weights of magnitude at most $(N+2)^d$,
the instruction count is $O_{F,d,\varepsilon}(N r^{3/2+\varepsilon})$
for every $\varepsilon>0$. The proof verifies a single execution from the
encoded input through the final answer, counting data preparation,
search, failed trials, numerical updates, and control flow. Word length
is logarithmic in the original ground size.

## 1. Problem and theorem

Let $A,B\in F^{r\times N}$ each have row rank $r$, where $1\le r\le N$.
Given $w\in\mathbb Z^N$, find a set $I$ of exactly $r$ original column
indices that maximizes $\sum_{i\in I} w_i$ subject to
$\det A_I\ne 0$ and $\det B_I\ne 0$. If no such $I$ exists, return an
infeasibility tag. The hypotheses that each represented matroid has rank
$r$ do not guarantee a common basis. Its existence is decided by the
program. Full-rank witnesses are not part of the encoded input.

**Theorem.** Fix an encoding of a finite field $F$, an integer $d\ge0$,
and $\varepsilon>0$. There are one finite instruction list and positive
constants $c_{\rm word},c_{\rm time}$, all chosen before $r,N,A,B,w$. On
every input above with $|w_i|\le(N+2)^d$, the program runs with
$b=c_{\rm word}(1+\lfloor\log_2(N+2)\rfloor)$ bits per word. It returns
a correct answer in at most $c_{\rm time}N r^{3/2+\varepsilon}$
instructions.

Lean statement:
[`WMI.deterministic_word_ram`](../WMI/DeterministicWordRAM.lean).
The fully expanded contract is independently type-checked by the
[release gate](../scripts/Release.lean.in).

## 2. Machine model

[Machine.lean](../WMI/Machine.lean) has a fixed register file, one flat
word-addressed memory, and separate finite code. Instructions are
literals, register moves, word addition, subtraction, low-word
multiplication, bitwise operations, shifts, comparisons, loads,
stores, jumps, and halt. No division or field/matrix oracle is a primitive.
The fixed-field arithmetic uses explicitly initialized representations
and scalar word instructions. The input consists of the two dimensions,
signed-magnitude weight words, and two row-major arrays of field words.
The initial registers and unused memory contain zero.

This gives a direct constant-instruction simulation on a scalar
Word-RAM with multiplication and logical shifts: each arithmetic and
memory instruction is already in that model; a comparison and branch
implement its control transfers. A shift by at least the word width
returns zero, which can be implemented by a word comparison and branch
if the host instruction masks its shift count. No numerical value
requires a unit-cost unbounded-integer operation. This model
correspondence is an explanatory observation; the Lean theorem counts
the precisely specified [interpreter](../WMI/Compiler.lean).

## 3. Algorithm

1. **Scaling and maintained state.** The semantic solver advances
   through the signed weight digits, maintaining primal dictionaries
   and priority data. A certified optimum or infeasibility condition
   closes the logical execution. The proof bounds the work of the
   scaling and search epochs, not just the number of successful
   augmentations. See [GXSolver](../WMI/GXSolver.lean) and
   [GXBilled](../WMI/GXBilled.lean).
2. **A native clipped trial.** The program classifies real signed
   priority records, sorts and deduplicates cutoff values, emits the
   mode and mate data, and makes both oriented numerical panels at
   their actual addresses. A fixed epilogue opens the selected trial
   region to the recursive interpreter. Failed trials advance to
   a doubled cap without requiring a clean copy of the whole
   dictionary. See [SearchPreflightComplete](../WMI/SearchPreflightComplete.lean),
   [SearchClinicStroke](../WMI/SearchClinicStroke.lean), and
   [SearchDynamicWork](../WMI/SearchDynamicWork.lean).
3. **Charged numerical work.** The two sides use actual clipped
   rectangular matrix products and a cache of rank-one corrections.
   No full virtual panel is billed as if all its entries were active.
   [PackedTileFamily](../WMI/PackedTileFamily.lean) proves the native
   matrix-product bound; [SearchPriceOverheadWhole](../WMI/SearchPriceOverheadWhole.lean)
   combines interval widths, row counts, packing, and routing.
   [SearchPriceRetry](../WMI/SearchPriceRetry.lean) pays for the actual
   doubling sequence, including rejections.

## 4. Aspect ratios and the common bound

Rank one has a linear scan. For general rank the final program switches
between two implementations with the **same input and output contract**.

| Regime | Counted work |
| --- | --- |
| Ordinary | Both live packed dictionaries, the two-sided search, repricing, numerical update, and scaling controller. [Ordinary family](../WMI/PivotAxisFamily.lean). |
| Very wide | Build a weighted replacement profile, solve the provably sufficient retained instance, and recover original labels. The compact search keeps the original word width. Its larger rank-dependent fixed-polynomial tariff is absorbed by the wide cutoff. [Compact family](../WMI/CostReducedWired.lean), [tariff bound](../WMI/CostReducedBillPoly.lean). |

The outer proof chooses the cutoff exponent before the input. It
selects a positive inner arithmetic slack smaller than the requested
$\varepsilon$, and absorbs the residual logarithmic factors into that
margin. The wide branch does not infer that a larger original word is
$O(\log r)$: its journal starts at $2^{b-1}-1$, one word below the midpoint of the
original address space. Actually visited trial buffers have a
separate polynomial bound on their locations. The two bounds are proved
in [SearchDynamicQueue](../WMI/SearchDynamicQueue.lean) and
[SearchClinicCapacity](../WMI/SearchClinicCapacity.lean).

[PivotAxisBridge](../WMI/PivotAxisBridge.lean) and
[CostUnifiedPoly](../WMI/CostUnifiedPoly.lean) assemble these cases at
one common word width. The final bound is for instructions in the
actual run; it is not just a count of field operations or a count of
abstract pivots.

## 5. Scope

The theorem is for a common **basis** of the given row rank, over a
fixed finite field, with polynomially bounded integer weights. It
does not establish the same bound for arbitrary real weights, assert
strong polynomiality for unbounded weight magnitudes, or remove the
positive exponent slack. It concerns weighted linear matroid
intersection, not parity. The formal result does not claim that the
program is practically competitive. The tensor provenance and
reproduction commands are in [audit.md](audit.md).
