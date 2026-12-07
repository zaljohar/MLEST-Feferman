# Erdős–Rado readout audit

The new isolated module is `MLEST/HUInfinity/ERReadout.lean`.

## Result and exact logical boundary

The module constructs the upper and lower carriers, their first-membership
isomorphism, the reserved assignment, and hence a concrete `ShiftFrame`
from `CountableDiagram m names` and finite auxiliary laws of **the ground
structure** `m`. It then proves:

- first and second extensionality;
- `FixedSubsetRep` and `UCAt` at grade two;
- `HasCompositionTable`, using the unchanged frozen `Comp2` predicate.

It is a readout theorem, **not** a ground-array existence theorem. The
explicit `ReadoutLaws m` hypothesis must be proved for a genuinely
constructed large auxiliary array. It includes the existing collection
laws, stage nonemptiness, code subsets, the five assignment laws, and the
existing `MixedTableSyntax.tableLaw`. No field assumes `HasCompositionTable`
of the extracted model. No field assumes an extracted `ShiftFrame` exists.
There are no new `axiom`, `sorry`, or `admit` declarations in this module.
The module and its ER imports have now compiled on Lean 4.36.0. The
`--trust=0` axiom reports for schema transfer, the concrete frame, Uniform
Collection, and the exact composition table list only `propext`,
`Classical.choice`, and `Quot.sound`.

## Schema transfer

The new `CountableDiagram` originally transferred parameter-free laws and
laws with named ground parameters. The exact table statement needs
arbitrary stage indices as parameters. The module derives this, rather
than strengthening the diagram by a new premise:

1. Use the frozen `closeAll` operation on the finite list of variable names.
2. Derive `transfer_open` from `CountableDiagram.transfer`.
3. Use `abstractFormula`, with even slots for variables and odd slots for
   literal parameters, to derive `transfer_schema`.

These are the same finite syntactic closure proofs used in the original
countable ground construction. They do not invoke preservation of
arbitrary external predicates or an infinitary truth predicate.

## Exact table calculation

Let `s` be the upper-reservoir code supplied by the transferred, unchanged
mixed-table law. Let `assigned Γ = j s`, using lower-reservoir surjectivity.
For every upper label `z`, the proof gives exactly:

    E₂(z, Γ)
      ↔ incidence(j z, assigned Γ)
      ↔ incidence(j z, j s)
      ↔ incidence(z, s)
      ↔ z ∈ mixedTable
      ↔ ∃ f g h, Triple1 E f g h z ∧ Comp2 E f g h.

The third equivalence is automorphism preservation of relation 8. The last
is the frozen `ShiftFrame.mixedTable_correct`, and its query is linked by
`Reading.table_correct` to `MixedTableSyntax.tableQuery_correct`. Thus no
weaker substitute for the category/functor/composition predicates is used.
Shifting the represented **code** is essential; arbitrary external subsets
are not assumed to be representable after shifting.

## Uniform Collection

The frame's lower assigned subset is a genuine code. Pointwise frame
fixedness gives pointwise fixedness of its ambient incidence fiber. The
already-written `ERCollection.fixed_code_representative` gives a stable
first representative fixed by `j`. This proves `FixedSubsetRep` and the
frozen certification then proves `UCAt` at grade two. No assumption is made
that a small-marked code has externally finite or countable extension in
the shifted diagram.

## Still required outside this module

- Existence of the large stage chain and elementary reservoirs, with all
  listed finite laws proved in their actual auxiliary encoding.
- Separation and matching/uniformity laws, uniform universal and powerset
  laws, first induction, arithmetic, and represented Choice.
- Transfer of the named first recursion law and the countable numeral
  fiber, then the `HasHUNNO` theorem.
- Applying the already-existing higher-level assembly and HU/Feferman
  endpoint to that constructed model.
- Endpoint integration and its own kernel and axiom audit. The readout
  module itself has compiled and passed its axiom audit.

A mathematical audit of the large-array proposal is being performed
separately. This readout does not make its premises true merely by
bundling them in `ReadoutLaws`.
