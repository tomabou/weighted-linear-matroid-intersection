# Native scalar Schur coefficient block

This is the scalar small-inner-dimension computation (A=V[:,P]J),
where the actually selected minor inverse (J) is stored in the right
half of the augmented inverse (each row is (2k) words). It is not the
subsequent packed product with the selected rows of (U).

* `SchurDot.exec` reads a contiguous skinny row and a strided inverse
  column with the two existing scalar field ROMs. It accumulates the
  negative sum (one multiply and one subtract lookup per term); the
  final subtraction from encoded zero converts it to the positive sum.
  The term loop has (1+15k) charged instructions and does not write
  memory; final negation costs four.
* `SchurRows.exec` writes each coefficient exactly once and then
  advances one coefficient column. It accounts for tests, jumps, and
  output address updates, not just field operations.
* `SchurCoefficients.exec` computes the physical (m	imes k) block
  by a fixed nested loop. It performs one test if (k=0); otherwise it
  costs (11+m[7+(15+15k)k]). Its high-register frame preserves
  r171/r172 and r220–239. All memory outside the output slab is
  unchanged. `compiled` states the result of the exact bytecode with
  its one HALT instruction added.
* `SchurCoeffBridge.exec` consumes the actual scalar inverse ABI: the
  work base and height in r238/r239, augmented base and width in
  r162/r163, and times/sub ROM bases r174/r175. Ten address-generation
  operations compute the skinny V base
  `sourceAt w k + m*k` and the coefficient output base
  `augmentedAt q w m k + k*(2*k) + 2*k`. The extra `2*k` excludes
  the Gauss normalizer's scratch row as well as its augmented matrix.
  The proof requires the output end `targetAt q w m k + m*k ≤ 2^b`
  and native row/column counters to fit. This is a numerical RAM-capacity
  obligation, not a proof hint to the program.
* Bridge output is exactly the `Packed.Broadcast.Raw` row-major
  contract. At return r122/r123/r124 are the coefficient base, row count,
  and column count respectively. The pointwise frame also proves that
  the original skinny values, inverse, field ROMs, and selected-row tape
  remain available for subsequent phases. The bound including setup is
  (21+37mk^2) before HALT.

Reproduce: `lake build WMI.TensorSchurCoeffBridge` and
`lake env lean -DwarningAsError=true tests/TensorSchurCoeffBridgeSmoke.lean`.
The interpreter smoke composes the actual selector/augmenter and
native inverse before multiplying, deliberately using a field encoding
where zero is not word zero. A separate case selects no columns.
