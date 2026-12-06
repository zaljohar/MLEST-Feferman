# MLEST–Feferman verification report

The Lean 4.36.0 build accepted all 67 Feferman modules and the preserved
MRPPT Complete module. This repository establishes the reviewed candidate
and strengthens it with a sentence-level consistency theorem. The full
Feferman acceptance criteria are still open.

## Reviewed theorem statements

```lean
theorem MLEST.Feferman.Operational.feferman_sized_candidate_model_exists :
    ∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanSizedCandidate m

theorem MLEST.Feferman.unlimited_reference_consistent :
    UnlimitedReferenceConsistent
```

Here `UnlimitedReferenceConsistent` is
`¬ Logic.Derives unlimitedReferenceTheory Empty [] (⊥ : L.Formula Empty)`.
The theory is the union of the original expanded reference theory with
the fixed-container comprehension and represented Choice sentence
schemas. The existing calculus and its soundness theorem yield the
consistency result from a model in Lean.

The construction enlarges stages through countable elementary
extensions with a reservoir and assigns represented codes while
preserving the finite-stage invariants. The direct limit supports the
original expanded theory together with both new schemas simultaneously.
The same membership carries represented categories and functors,
relational and mixed structures, raised set operations, Yoneda,
conditional Freyd adjunctions and directed-tail Kan systems. The new
size bound for comma object and arrow labels uses represented
injections and represented Choice. The final carrier has type `Type`
in the theorem, just as in the preserved reference model.

## Five locks

1. **Independent Comparator. Open.** The repository contains frozen
   fixtures for earlier MLEST/MRPPT endpoints. An independently frozen
   Feferman statement fixture for the requested full endpoint is absent.
2. **Lean kernel and trust-zero axiom audit. Passed for the reviewed scope.**
   All Feferman modules built. The 233 listed axiom reports match the audit
   source and contain only `propext`, `Classical.choice` and `Quot.sound`.
3. **Paranoid replay. Passed for the reviewed scope.** Both
   `Operational.SmallCommaKan` and `ReferenceConsistency` returned zero
   under `leanchecker-paranoid`.
4. **Independent proof checking. Passed for the reviewed export.**
   Con-Leche and Con-Ron each accepted 15,344 declarations in verified
   mode. Lean4Lean checked 15,345 declarations. Nanoda reported zero
   typechecker errors across 16,465 declarations and one axiom
   pretty-printer error. All four commands returned zero. The checkers
   count declarations according to their own import conventions.
5. **Reproducibility and dependency integrity. Partial.** The review
   records the exact checkout revisions and clean tracked trees of all
   nine dependencies. The preserved expanded and MRPPT manifest checks
   passed. The new manifest covers the reviewed Feferman source and
   replay inputs. The build reused the workspace's pinned dependencies
   and previously built MRPPT objects. A clean independent end-to-end
   The scoped replay reproduced the exact endpoint export SHA-256.
   replay for the full endpoint remains outstanding.

## Seven semantic audit groups

1. **Syntax and language fidelity.** `ReferenceConsistency.lean`
   expresses the new schemas as sentences of the original membership
   language and relates sentence realization to auxiliary validity.
   General external algebraic formula translation remains open.
2. **Definitions and statement fidelity.** Exact membership graph
   representations occur in the candidate. The size-based Kan result
   uses the specialized `SmallCommaCocomplete` hypothesis. The Freyd
   reduction uses represented small products and binary equalizers
   together with their preservation. The general represented
   small-diagram bridges remain open.
3. **Axiom and schema fidelity.** `strength_schema_fidelity` states
   equivalence between satisfaction of the added sentences and FCC plus
   represented Choice. `unlimited_reference_model` combines this with
   the frozen expanded theory.
4. **Simultaneous model construction.** `unlimited_model_exists`
   constructs a single witness for `ExpandedTheory m ∧ FCC m ∧ RC m`.
   The candidate endpoints use operational grade views of that witness.
5. **Induction and arithmetic interpretations.** The frozen expanded
   and MRPPT source integrity checks passed and the MRPPT complete
   endpoint rebuilt. Arithmetic and induction continue to come from
   the preserved reference theory. The original MRPPT seven-group
   semantic script also replayed successfully. A fresh semantic
   certification of all arithmetic interpretations in the full Feferman
   endpoint remains outstanding.
6. **Dependency and assumption audit.** The axiom inventory and
   dependency pins passed for the reviewed scope. Freyd's solution
   family, product and equalizer hypotheses and the Kan colimit
   hypotheses remain explicit. The bounded-fiber grade in the size
   argument is an actual hypothesis.
7. **Soundness and endpoint correspondence.** Syntactic consistency
   follows in Lean for the strengthened reference theory. A formal
   reduction from ZFC consistency is still missing. The formal
   same-grade diagonal theorem excludes a classifier with unrestricted
   evaluation at its own grade. Raised graph constructions use higher
   grades, so they do not supply the same-grade evaluator assumed in
   that theorem. The proof does not settle Ernst's theorem.

`verification-feferman/` holds the current run evidence. Other
verification directories include historical results. Run
`bash scripts/replay-feferman-reviewed.sh` with the pinned toolchain
and repository dependencies to replay the scoped build, trust-zero
inventory, paranoid checks and export.

The independent checkers were run with the following commands, where
`export` is the path to the endpoint NDJSON file.

```bash
lake env con-leche --verified --jobs=2 "$export"
lake env con-ron --verified --jobs=2 "$export"
lake env nanoda_bin verification-mrppt/nanoda.json < "$export"
lake env lean4lean --import "$export"
```
