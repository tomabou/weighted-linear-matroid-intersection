# Frozen priority layout: Word-RAM building blocks

The layout belongs to one GX Step, not to each pivot. A priority rank
pass furnishes an orientation-specific permutation `P`: physical
column number to permanent label. Padded/inactive positions remain
holes; moving a label between basis/free slots does not change `P`.
A separate row order contains old basis **slot** IDs, not permanent
column IDs.

## The packed transpose

`StepTranspose.Planes.compiled` is a fixed flat Word-RAM program over
a fixed q-plane alphabet. Runtime row and column counts are unpadded.
It computes both tile counts, strides, and every source/destination
tile address on the RAM; no descriptor tape is a premise. Each
L-by-L dyadic tile is gathered one word per row, transposed by
exchange masks and shifts for each index bit, then physically
scattered one word per row. Masks are computed from the current stride
and tile size without advice or per-entry lookup.

For L = 2^H, the program's verified upper bound, including halt, is

    105*q*(floor(z*y/L) + z + y + L)*(H+1) + 1

The program operates over allocated padded source/destination banks,
one guard row per bank plus space for the last interleaved plane, and
one disjoint L-word scratch tile shared across all planes. Caller
registers r6/r7 are the source/destination base; r8/r9 are unpadded
dimensions z/y; r12 is scratch; r13 is q; r16 is L; r17 is H.
`Planes.Room` records exact word-width fit and separation; the write
frame is outside the destination and scratch. Input tail bits and
padded rows can be arbitrary without influencing any valid result.

If a later component may inspect the absent lanes, the charged
`StepTranspose.TailRows.exec` pass canonicalizes the last packet of
each live row in at most `1+(13+6*q)*rows` instructions. It writes
only those packets, preserves valid lanes, and uses the field's real
zero encoding. It is not a scalar re-pack. For a support-mask matrix
with a single Boolean plane, verify the analogous valid-lane mask
at its consumer before extracting a set bit.

## Physical reordering and activation

`PriorityRows.compiled` moves packed rows according to a supplied
physical slot tape, at exactly
`1+rows*(10+ceil(cols/L)*(11+7*q))` body instructions. Its packet-index
iota is computed once with the independent `IndexCopy.iota_exec`
producer. `PriorityColumns.compiled` links two complete transposes
and that physical row permutation with 28 charged setup instructions;
the resulting matrix is exactly `X(i,ρ(j))`, with arbitrary untouched
guards. Neither command compacts lanes by scalar per-entry loads.

When physical reordering is finished, `StepActivate.ready` installs
the **already packed** baseline and an empty history at normal
`Mirror.layout` geometry. Its charged prelude computes packet counts
and pointers, then initializes only the fixed field ROM. This route
does not call the original cold scalar-matrix packer. The destination
of the permutation pass must be chosen to be the new mirror's packed
baseline address. If the old history was nonempty, flush it first;
the activation theorem never drops real unapplied corrections.

`TailRows.cold_exec` derives the final packet address and valid lane
count from the same unpadded dimensions and dyadic width. It adds
only a constant header to the packed per-row tail mask, and if the
width is zero it never dereferences a final packet.

## Building and using the Step-frozen position table

`Position.make_inverse` consumes an existing physical→permanent
order tape and writes its inverse in `3+8*n` instructions. It does not
sort, change the order tape, or read future pivot choices. Inputs
are r95=forward tape pointer, r97=number of labels, r99=inverse tape
base. The output is `Position.Image`; the supplied inverse pointer
is unchanged.

`Position.lookup` translates a selected permanent label in r93 to the
frozen physical position in exactly two instructions, using inverse
base r99 and temporary r94. Its memory is read-only. In a two-bank
controller, select the corresponding r99 for each orientation; it is
not the mutable GX inverse label map. Reserve these maps across a Step,
and reinitialize only when entering the next Step.

The pivot's numerical history uses this fixed physical order. The
commutation lemmas in `PivotCrossPermute` explain why the frozen
permutation commutes with updating V, preparing a pivot at a translated
column, and flushing. No per-pivot reconstruction of the layout.
Row/column priority-order selection, indexed copies, and insertion
into the controller are separate from the transpose theorem.

## Reproduction

    lake build WMI.StepPriorityColumns WMI.StepActivate WMI.PivotPermuteIndex
    lake env lean -j1 -DwarningAsError=true tests/StepTransposeSmoke.lean
    lake env lean -j1 -DwarningAsError=true tests/StepTransposeRectSmoke.lean
    lake env lean -j1 -DwarningAsError=true tests/StepTransposePlanesSmoke.lean
    lake env lean -j1 -DwarningAsError=true tests/StepPriorityRowsSmoke.lean
    lake env lean -j1 -DwarningAsError=true tests/StepPriorityColumnsSmoke.lean
    lake env lean -j1 -DwarningAsError=true tests/StepActivateSmoke.lean
    lake env lean -j1 -DwarningAsError=true tests/PivotPermuteIndexSmoke.lean

The smoke tests run the actual bytecode, including a 3-by-5 rectangle
through a full two-plane pass with nonzero padding, followed by field
zero tail cleanup. The separate position test checks a non-identity
permutation and exact lookup after its inverse was built by the RAM.
