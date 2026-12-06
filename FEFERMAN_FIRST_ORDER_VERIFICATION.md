# First-order syntax adequacy

`MLEST.Feferman.Operational.FirstOrderAdequacy` translates Mathlib
`Language.Term`, `Language.BoundedFormula`, and sentences. Free
variables use even slots and bound variables use odd slots. The
correctness proof checks the update at a quantified variable against
Mathlib's `Fin.snoc` semantics.

`firstOrderCompile_correct` proves truth preservation through the
original membership-only compiler and retains its below-level-3
bound. `representedStructure` interprets functions from the actual
represented operation graphs. The proof obtains a represented tuple
from the declared coordinates, then reads the unique output from
`MixedValid`. Relation symbols are interpreted by reading represented
tuple graphs. `standard_sentence_correct` identifies Mathlib sentence
truth in this decoded structure with `SentenceHolds` on the translation.

The language-to-code association is explicit. For function symbols,
`FunctionLabelsValid` checks the symbol and operation entries and
requires that the finite coordinate enumeration is distinct and
covers the input code. The bridge applies to such labelled
signatures. It does not choose a labelling of every external signature.

The new module is additive. The submitted semantic candidate theorem
and its previously audited source remain unchanged. See
`verification-feferman-first-order/` for the build, axiom audit, and
paranoid replay. The prior Comparator and external checker evidence
cover the unchanged consolidated candidate and precede this addendum.

The ZFC argument remains in `FEFERMAN_ZFC_JUSTIFICATION.md`.
The pinned Mathlib provides a semantic set-theory development through
`ZFSet`. A formal proof that the strengthened MLEST model construction
is derivable in a ZFC calculus, and an arithmetized consistency
reduction, remain open.
