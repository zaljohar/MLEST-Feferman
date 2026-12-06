# MLEST–Feferman semantic candidate verification

The repository builds under Lean 4.36.0. The ten submitted modules
compile and the consolidated candidate is kernel-checked. The three
new mathematical bridges cover represented comma diagrams for graded
Kan, represented small diagram limits for Freyd, and finite labelled
algebraic syntax for closed model categories. The original source
manifests for expanded MLEST, MRPPT and the prior Feferman candidate
passed without source changes to those modules.

## Exact consolidated statement

```lean
theorem MLEST.Feferman.Operational.feferman_semantic_candidate_and_consistency :
    (∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanSemanticCandidate m) ∧
      UnlimitedReferenceConsistent
```

The complete declaration is in
`MLEST/Feferman/Operational/RemainingObligations.lean`.
`FefermanSemanticCandidate` retains the previous candidate on the
same membership and adds the general Freyd bridge, algebraic term
semantics and closed model categories at every operational grade.
`UnlimitedReferenceConsistent` abbreviates
`¬ Logic.Derives unlimitedReferenceTheory Empty [] (⊥ : L.Formula Empty)`.
`FEFERMAN_ZFC_JUSTIFICATION.md` gives the mathematical argument in
ZFC and records the formal proof obligation still open.

## Verification locks

1. **Comparator passed for the submitted candidate.** The status and log are in
   `verification-feferman-remaining-obligations/comparator/`. The
   separately written fixture specifies the three added clauses and
   discharges them from the component theorems. It imports the
   component modules and has no import of the consolidated endpoint.
   It uses the same public predicates for the component mathematics,
   so it checks the submitted consolidation and its foundation
   dependencies. Full ZFC-relative consistency lies outside its
   statement.
2. **Kernel and trust zero.** The requested script builds the new
   chain and checks 13 comma-diagram and 67 remaining-obligation
   axiom reports. The inventories match exactly and contain only
   `propext`, `Classical.choice` and `Quot.sound`. The full
   Feferman and MRPPT build log is included.
3. **Paranoid replay.** The requested script completed
   `leanchecker-paranoid` on the new consolidated module, then
   exported the named endpoint.
4. **Independent checking.** All four external checkers returned
   zero. Con-Leche and Con-Ron each accepted 15,671 declarations in
   verified mode. Lean4Lean checked 15,672 declarations. Nanoda
   checked 16,823 declarations without typechecking errors and
   reported one axiom pretty-printer error.
5. **Reproducibility and dependency integrity.** The reviewed source
   manifests passed. The installed revisions of all nine dependencies
   match the pinned manifest, and their tracked trees were clean.
   The clean replay rebuilt the ten submitted modules and reproduced
   the exact endpoint export bytes. The pinned dependency and unchanged
   baseline build caches were reused.

## Semantic audit groups

| Group | Finding |
| --- | --- |
| Syntax and language fidelity | The compiler emits the original membership-only syntax below level 3. Fresh variables, guarded quantifiers, nested terms and independence of the initial valuation for closed sentences have proofs. The extra relational readout proves exact agreement with an actual represented tuple. The source uses its coordinate-labelled syntax. A separate adequacy theorem for an external first-order library's syntax is absent. |
| Definitions and theorem statements | The comma category has six represented fields and a represented projection. Colimits translate in both directions by reindexing actual component graphs and preserving mediator equations. Kan quantifies over represented grade-two input diagrams in each operational grade view, with colimits relative to the tail stage and a common finite bound on hom-size witness grades. Freyd quantifies over diagrams whose shape and maps may have distinct finite grades, and over cones at every finite grade. Its completeness and continuity implication uses a size reservoir with four distinct labels to include the parallel pair. |
| Axioms and schemas | Fixed-container comprehension and represented Choice are sentence schemas of the original language. The realization equivalence and model theorem are checked. |
| Simultaneous model | The strengthened existence theorem starts from the constructed two-level model with Choice, preserves the schemes at each depth, then transfers them and the common arithmetic names to one ultraproduct. Every grade-view conclusion uses that same membership. |
| Induction and arithmetic | The consolidated model yields the preserved `HasFirstPA` and `HasZ2` fields. Earlier proofs, frozen arithmetic source and the preserved MRPPT endpoint supply their interpretation. |
| Dependencies and assumptions | Categories, functors, local smallness, preservation and solution families remain explicit. The revised categorical bridges discharge the separate comma-colimit and product/equalizer existence premises from their stated small-diagram hypotheses. The finite capacity and bounded-grade conditions remain visible. |
| Soundness and correspondence | The final theorem verifies ordinary Lean nonderivability of bottom for the strengthened reference theory. It has no arithmetized ZFC premise. The verified diagonal obstruction applies to a classifier and its evaluator at a single grade. Raised collective evaluation uses a higher grade, so the diagonal extension constructed there need not occur in the original collection. The endpoint addresses the membership-raised requirements, and the repository does not formalize Ernst's general impossibility proof. |

`AuditFefermanSemanticGroups.lean` supplies executable witnesses
and 27 axiom reports for all seven groups at the submitted scope.
The preserved MRPPT seven-group script also replayed successfully.
The open ZFC result prevents certification of the full requested
endpoint. The historical incoming status documents remain in the
repository for provenance.

## Replay

Run `bash scripts/check-feferman-remaining-obligations.sh` with the
pinned toolchain. After building
`MLEST.Feferman.Operational.AlgebraicRelationSemantics`, run
`lake env lean --trust=0 AuditFefermanSemanticGroups.lean`.
The separate Comparator replay command is
`bash scripts/check-feferman-semantic-comparator.sh`.
That command needs a working Bubblewrap environment. The archive
contains the endpoint export, its checksum, checker outputs,
the Comparator fixture and its hash, and the checked build and audit logs.
