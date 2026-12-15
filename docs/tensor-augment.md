# Native minor augmentation

`Augment.exec` takes the immutable scalar row-major full-column skinny
matrix (M=U[:,P]) and the actual selected row-index tape used by
`SelectLoop.minor_exec`. The theorem does not assume or compute
invertibility: the minor selection theorem supplies that separately.

Registers at entry:

| register | content |
|---|---|
| r160 | start of the H-by-k scalar matrix |
| r161 | start of the k row-index words |
| r162 | start of the disjoint k-by-2k output |
| r163 | dimension k |

The finite field and its encoding are fixed. Row IDs are ordinary
natural Word-RAM addresses, while matrix leaves are field codewords.
The machine multiplies each row ID by (k), copies precisely that
row, then writes the corresponding encoded identity row. It does not
read an uninitialized output slot. The row-index tape and original
matrix are framed, even when some selected rows would repeat.
The application obtains distinct rows and a nonzero determinant from
the preceding actual selector.

`Augment.Image.read_aug` expresses a physical output cell at any
`Fin (2*k)` column. The left half is
`Augment.Selected M sel = M.submatrix sel id`; the right half is the
identity. `Augment.saves` protects r171, r172, r174, r175, r188 and
all of r220–237; the actual result also preserves r160 and r163.

The exact body cost is (6+k(15+17k)) logical Word-RAM instructions.
`Augment.compiled` adds the halt. For (k=0), no row is read and no
word is written. Reserve (2k^2) disjoint output words in the
lease; the theorem checks addresses and width via `Augment.Room`.
It does not execute inversion or form the subsequent residual.

Reproduce:

    lake build WMI.TensorAugment
    lake env lean -j1 -DwarningAsError=true tests/TensorAugmentSmoke.lean

The smoke test executes the actual compiled bytecode with a noncontiguous
row selection and a finite field whose zero code is not the integer
zero, and also checks zero-width execution and preserved register pins.

## From the native selector to Gauss

`AugmentBridge.compiled` starts with the actual skinny source matrix and
the counted selected-column tape used by the existing GatherSetup
selector. The program executes that actual selector, so the chosen
**row** list is an output, not an input. It parks the original work base
and height in r238/r239, reads the returned count from r202, and
computes all three source, index, and output pointers on the RAM.
The augmented base is exactly `romAt + 2*FieldInit.span q`; its live
value is restored into r162 at the end, with the logical width k live
in r163. r174/r175/r188 are explicitly
reconstructed as the multiplication/subtraction/inverse ROM pointers,
rather than relying on their values surviving selector scratch use.

The theorem supplies the chosen row tape and injectivity, the physical
`GaussImage.Holds` of the augmented square, `Gauss.Good` at pivot zero,
the ROM records, and a frame outside the selector/ROM/augmentation area.
It preserves r171/r172 and r220–237. Its cost bound before halt is
`SelectLoop.ticks k h h + 8*FieldInit.span q + 48 + Augment.ticks k`.
Inversion and the normalized-row scratch beyond the augmented image
remain separate.

    lake build WMI.TensorAugmentBridge
    lake env lean -j1 -DwarningAsError=true tests/TensorAugmentBridgeSmoke.lean

That smoke exercises the same bytecode at exact fuel 1094 on a skinny
matrix whose first row is rejected and exact fuel 801 with zero columns.
