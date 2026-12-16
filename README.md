# Weighted Linear Matroid Intersection on a Word RAM, Verified in Lean

**[Project website](https://tomabou.github.io/weighted-linear-matroid-intersection/) · [日本語](https://tomabou.github.io/weighted-linear-matroid-intersection/ja.html)**

Given two full-row-rank $r\times N$ matrices over the same fixed finite field, a deterministic program finds a **maximum-weight common basis** or reports that none exists. For polynomially bounded signed integer weights and every fixed $\varepsilon>0$, Lean proves correctness and a worst-case bound of **$O_{F,d,\varepsilon}(N r^{3/2+\varepsilon})$ scalar instructions** for the same run on logarithmic-bit words.

**[Main theorem](WMI/DeterministicWordRAM.lean)** · **[Exact statement](WMI/Contract.lean)** · **[Technical note](docs/technical-note.md)** · **[Reproduce the proof](docs/audit.md)**

## Running times at a glance

Both projects study exact deterministic algorithms. Here $N$ counts columns, $r$ is the row rank and $W\ge 2$ bounds the absolute integer weights.

| Problem | Result | General bound | When $r=\Theta(N)$ |
|---|---|---|---|
| [Intersection](https://github.com/tomabou/weighted-linear-matroid-intersection#readme) | [Gabow–Xu](https://doi.org/10.1006/jcss.1996.0054), integer scaling | $O(Nr^{1.77}\log(rW))$ | $O(N^{2.77}\log(NW))$ |
| | **[Lean · Word RAM](https://github.com/tomabou/weighted-linear-matroid-intersection/blob/main/WMI/DeterministicWordRAM.lean)** | **$O(Nr^{3/2+\varepsilon})$** | **$O(N^{5/2+\varepsilon})$** |
| [Parity](https://github.com/tomabou/weighted-linear-matroid-parity#readme) | [Iwata–Kobayashi](https://arxiv.org/abs/1905.13371), arithmetic operations | $O(rN^3)$ | $O(N^4)$ |
| | [Lean · arithmetic RAM](https://github.com/tomabou/weighted-linear-matroid-parity/blob/main/Lean/PortEpochWeightedParityMain.lean) | $O(rN^{5/2+\varepsilon})$ | $O(N^{7/2+\varepsilon})$ |
| | **[Lean · Word RAM](https://github.com/tomabou/weighted-linear-matroid-parity/blob/main/word-ram/Lean/WordCPUMain.lean)** | **$O(rN^{5/2+\varepsilon})$** | **$O(N^{7/2+\varepsilon})$** |

The **Word RAM** rows count instructions on logarithmic-bit words for a fixed finite field, a fixed polynomial weight bound and any fixed $\varepsilon>0$. The table suppresses constants depending on fixed parameters. The two cited papers give historical benchmarks in their respective models.

Intersection maximizes the weight of a common basis in two matrices. [Weighted linear matroid parity](https://github.com/tomabou/weighted-linear-matroid-parity#readme) minimizes the weight of whole pairs forming a basis in one matrix. For intersection, the new bound is linear in $N$ at fixed rank, even for very wide matrices.

## One set of labels, two bases

Columns with the same label describe the same element in two different representations, $A$ and $B$. Choose exactly $r$ labels $I$ to maximize

$$
\sum_{i\in I}w_i
\qquad\text{subject to}\qquad
\det A_{:,I}\ne 0 \quad\text{and}\quad \det B_{:,I}\ne 0.
$$

For example, let $e_1,e_2$ be the standard basis over $\mathbb F_2$. Each row below describes one label. The weights are ordinary signed integers.

| Label | Column in $A$ | Column in $B$ | Weight |
|---|---|---|---:|
| 0 | $e_1$ | $e_1$ | 9 |
| 1 | $e_1$ | $e_2$ | 7 |
| 2 | $e_2$ | $e_1$ | 5 |
| 3 | $e_2$ | $e_2$ | −1 |

Taking label 0 rules out label 1 in $A$ and label 2 in $B$. That forces the choice of label 3, giving weight $9-1=8$. **Labels 1 and 2 win** with weight $7+5=12$. They form a basis in both matrices, in opposite orders.

Full row rank alone does not guarantee success. For $r=1$, the matrices $A=(1,0)$ and $B=(0,1)$ each have a basis, yet no label works for both. The [output specification](WMI/GXCertificate.lean) requires a correct infeasibility report in this case.

## What the instruction bound includes

The [machine](WMI/Machine.lean) starts with zeroed registers, the input in flat memory and a separate finite instruction list. It reads the dimensions, signed weights and two row-major matrices. The [interpreter](WMI/Compiler.lean) counts scalar instructions through the final halt. There is no primitive for division, field arithmetic, matrix multiplication or optimization.

For rank one, a linear scan suffices. For larger ranks, the number of columns relative to the rank determines how the program spends its time.

| Input shape | How the program handles it | Proof entry points |
|---|---|---|
| Ordinary | Maintain two packed matrix representations, search on both sides and update prices as the weight digits are processed. | [Scaling](WMI/GXSolver.lean) · [Ordinary solver](WMI/PivotAxisFamily.lean) |
| Very wide | Retain a smaller set of representatives that preserves the optimum, solve that instance and recover the original labels. | [Reduced solver](WMI/CostReducedWired.lean) · [Cost bound](WMI/CostReducedBillPoly.lean) |

Two details matter for the bound. The search can reject a trial and retry with a doubled limit, so the proof [charges the failed trials too](WMI/SearchPriceRetry.lean). The numerical work includes [packing and executing rectangular products](WMI/PackedTileFamily.lean) and [routing the results](WMI/SearchPriceOverheadWhole.lean).

The [two branches](WMI/PivotAxisBridge.lean) share a word width determined by the original $N$, even after the wide instance shrinks. The [technical note](docs/technical-note.md#4-aspect-ratios-and-the-common-bound) explains how the cutoff and exponent slack yield one bound across aspect ratios.

## The exact Lean claim

```lean
theorem deterministic_word_ram {F : Type} [Field F] {q : ℕ}
    (enc : F ≃ Fin q) (d : ℕ) (ε : ℝ) (positive : 0<ε) :
    EpsilonUniform enc d ε
```

[`WMI.deterministic_word_ram`](WMI/DeterministicWordRAM.lean) fixes the field encoding, degree $d$ and slack $\varepsilon$. [`EpsilonUniform`](WMI/Contract.lean) then chooses one program and two positive constants **before** the dimensions, matrices and weights are known.

For every $1\le r\le N$ with both matrices of rank $r$ and $|w_i|\le(N+2)^d$, the word width $b$ and instruction count $t$ satisfy

$$
b=c_{\rm word}(1+\lfloor\log_2(N+2)\rfloor),
\qquad t\le c_{\rm time}N r^{3/2+\varepsilon}.
$$

The matrices come without rank witnesses. The program returns original column labels. The objective fixes the cardinality at $r$, even when some weights are negative. The theorem leaves open the endpoint $\varepsilon=0$ and does not give the same guarantee for unbounded weights.

## Reproduce the proof

Use Bash, Python 3.10+ and [Lean 4.34.1](lean-toolchain) in a fresh checkout. [Lake](lake-manifest.json) pins the dependencies.

```sh
git clone https://github.com/tomabou/weighted-linear-matroid-intersection.git
cd weighted-linear-matroid-intersection
lake exe cache get  # optional dependency cache
bash replay.sh --release
```

The [release check](scripts/replay.py) compares the [proof inputs](sources.sha256) with their recorded hashes, builds the sources and [audits declarations and axiom dependencies](scripts/Audit.lean). It checks the theorem against the [expanded contract](scripts/Release.lean.in) and runs `leanchecker --fresh` in an empty kernel environment. A successful run ends with `Release statement and project checks passed.` See the [audit guide](docs/audit.md) for the difference between development and release checks.

This repository distributes the formal proof and replay tools. The theorem establishes the existence and cost of a finite program. No prebuilt solver or wall-clock benchmark is included.

## Related work and provenance

[Weighted linear matroid parity](https://github.com/tomabou/weighted-linear-matroid-parity) asks for whole pairs of columns in a single representation. Here the same labels must form a basis in two representations.

The proof development used AI assistance. The [origin record](LICENSES/OAI-ORIGIN) and [Apache-2.0 notice](LICENSES/OAI-Apache-2.0.txt) cover the vendored tensor-geometry sources under [OAI](OAI/).
