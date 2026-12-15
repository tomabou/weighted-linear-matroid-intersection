# Scalar elimination append: composition notes

The candidate residual is already stored in scalar field-encoded words.
The history is chronological: row (k) at `historyRows + k*d`, pivot
column (k) at `historyIndices + k`. This kernel does not read unfilled
history or compute the candidate residual.

* `ElimCommit.line` executes the fixed structured scalar program, finds
  the first nonzero encoded field entry, and stores its column and the
  normalized row. It uses at most `20*d+17` instructions. A zero row
  sets r74 to zero and does not change memory.
* `ElimCommit.compiled` gives the same result through the actual PC
  interpreter with the halt charged, at most `20*d+18`.
* `ElimCommit.append_from_sweep` is the contiguous-history bridge.
  After `ElimSweep.exec`, r181 is the residual base, r182 and r183
  are the first inactive row and index pointers, r185 is `d`, and
  r174 holds the multiplication ROM. The caller puts the inverse ROM
  pointer in r188. The bridge copies these six words into r60–65 and
  executes the kernel. Total instructions: at most `20*d+23`.
  Registers below 60 and above 77 are unaffected by the bridge; the
  unwrapped kernel preserves all registers below 66 and above 77.

Read the result as r74 = 0 or 1. On success r72 and the index cell hold
the true first nonzero index. The specified normalized row is
`(reduce ps X j)⁻¹ • reduce ps X`. The proof reconstructs
`ElimSweep.History` for `Eliminate.append ps X j`; the existing
`Eliminate.append_echelon` independently extends the algebraic
invariant using the nonzero pivot supplied by this theorem.

The frame is exact outside the destination row and destination pivot
cell; old rows and index storage are protected by the contiguous
nonoverlap premise. The caller proves polynomial room, provides the
standard field ROM, and preserves its cells by this frame (so neither
target overlaps the ROMs). The transition does not yet write the
retained original label, run the leaf candidate loop, or prove a
whole wide-profile bound.

Reproduce with `lake build WMI.TensorElimCommitBridge` then
`lake env lean -j1 -DwarningAsError=true tests/TensorElimCommitSmoke.lean`.
The smoke test executes the bridge over F₅ with zero encoded as 4,
including a later first pivot, intact preceding history, and an exact
zero that leaves the inactive cells untouched.
