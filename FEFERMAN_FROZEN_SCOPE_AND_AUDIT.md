# MLEST–Feferman: frozen theorem and verification assessment

## Decision and source provenance

The agreed target is the membership-raised reformulation of Feferman's programme, not the original unrestricted programme. Freeze the already checked consolidated theorem. Do not require a machine-generated derivation of the whole model construction in an encoded object-language ZFC calculus. That would be a separate foundational project, not a missing step in the ordinary mathematical ZFC-relative consistency argument.

This package is based on the user-supplied `MLEST_Feferman_Binary_Proof_Source (1).zip`. All 323 Lean source files, existing specifications, build configuration, scripts, historical reports and retained logs are unchanged. The subsequent uncompiled certificate-depth, frontier, guarded-reduction and internal-ZFC continuations are not imported from later archives. Existing optional numerical/ZFC addenda in the Codex baseline are retained unchanged for provenance; they are not prerequisites of the frozen categorical theorem. Four generated `endpoints.ndjson` proof exports are omitted from the source-only ZIP; their original checksums and logs are retained. In particular, the consolidated export was checksum-checked against the full original archive before omission. `FROZEN_EVIDENCE_CHECKS.json` records the current checksum and log-inventory checks. The original full Codex archive remains the source of the omitted exports.

## 1. Exact checked endpoint

File: `MLEST/Feferman/Operational/RemainingObligations.lean`.

```lean
theorem MLEST.Feferman.Operational.feferman_semantic_candidate_and_consistency :
    (∃ (B : Type) (_ : Nonempty B) (m : Membership B), FefermanSemanticCandidate m) ∧
      UnlimitedReferenceConsistent
```

Here `UnlimitedReferenceConsistent` is exactly

```lean
¬ Logic.Derives unlimitedReferenceTheory Empty [] (⊥ : L.Formula Empty)
```

The existential quantifier is not a model-existence hypothesis. The proof invokes `feferman_semantic_candidate_model_exists` and `unlimited_reference_consistent`. The former retains the preceding fields on one common membership structure; the latter is a genuine nonderivability theorem for the strengthened reference theory. The independently checked `unlimited_reference_consistent_via_finite_stages` gives a second route to this nonderivability result.

Neither theorem, by itself, is an object-language ZFC derivation or a kernel-checked arithmetized implication from Con(ZFC). The ordinary mathematical metatheorem is justified separately in `FEFERMAN_FROZEN_ZFC_ARGUMENT.md`.

## 2. Mathematical scope audit

| Agreed goal | Actual source/specification | Exact boundary |
|---|---|---|
| Strengthened MLEST | `UnlimitedTheory`, `strength_schema_fidelity`, `two_level_exists_with_choice`, `advance_strengthened`, `strengthened_limit` | Expanded MLEST plus fixed-container comprehension and represented Choice at each grade ≥2; not a derivation of these added schemes from every unmodified model. |
| Category of categories | `FefermanCandidate.selfCat`, `.raisedCats` | Second-level self-containing category; raised categories of categories at each fixed grade. No all-grade internal category is asserted. |
| Structure categories | `.relationalCats`, `.mixedCats`, `.finiteSignatures`, `.relationalModels`, `.mixedModels`, `.fullSubcats`, `HasClosedAlgebraicModels` | Represented signatures and formula filters, arbitrary fixed grade; not a category of every external structure. `FirstOrderAdequacy.lean` separately checks the standard-language readout for valid labelled signatures; it does not choose every such labelling. |
| Functor categories | `.functorCatsTwo`, `.raisedFunctors` | Original cylinder categories and raised fixed-grade functor categories. No simultaneous collection of all finite-grade transformations. |
| Arithmetic | `UnlimitedTheory` retains `ExpandedTheory`; audit example obtains `HasFirstPA m ∧ HasZ2 m` | Internal second-order arithmetic uses the represented second-level subsets of its designated number domain, not all external subsets. |
| Indexed products | `HasRaisedSetOperations` in `SetOperationsEndpoint.lean` | Grade-r flat family of allowed pairs, section labels at r, collection at r+1 and evaluator at r+2. Uniformly flat grade-r input families factor uniquely by graph values. Not an ordinary product against all higher-grade families. |
| Canonical quotients | `HasRaisedSetOperations` | Actual class labels, projection and compatible mediator; mediator at max(r,k)+1 when input map is at k. Uniqueness is on the quotient domain, not equality of arbitrary off-domain graph codes. |
| Yoneda | `HasRepresentedYoneda` | Presheaves and transformations carry finite representations; canonical Yoneda action and all component transformations are represented. |
| Freyd | `HasRepresentedFreyd`, `HasFreydLimitReduction`, `HasGenuineSmallFreydBridge` | Genuine cone universal properties across finite grades; represented small-diagram completeness, continuity, local smallness and solution families. Reservoir must accommodate the finite parallel-pair shape. A single represented adjoint and natural hom correspondence result. |
| Left/right Kan | `HasTailDirectedKan`, `HasTailRightKan`, `HasSizeBasedLeftKan`, `HasSmallDiagramCommaBridge`, `small_diagram_right_colimit_tail` | Grade-relative colimits exist on a common finite tail; the size-based sufficient condition uses a represented square injection and a common finite bound on the local hom-size witnesses. Exact direct-limit correspondence on extensional represented graph values. Comparison and stage maps are individually coded, not the whole infinite system as one internal map. |
| Naturality | `kan_pre_direct`, `kan_post_direct` and related laws | Checked companion theorems applicable to each operational grade view of the same model; not an assertion of an internal all-grade exponential. |
| Diagonal boundary | `HasDiagonalBoundary` | No same-grade universal classifier and evaluator for all subsets. This is not a formalization or refutation of Ernst's full theorem. |
| Relative consistency | `unlimited_reference_consistent`, `unlimited_reference_consistent_via_finite_stages`, ordinary ZFC argument | Lean nonderivability is checked; ZFC formalizability of the set construction is justified mathematically, not by an encoded ZFC proof term. |

The ordinary mathematical hypotheses in the categorical theorems are not hidden consistency assumptions. They must be stated when applying the theorems. We retain the scope restrictions rather than declare the ungraded Feferman programme solved. The operational grade view does not assert adjacent uniformity across skipped levels. No new topos, ETCS, saturation, completely uniform reservoir or ordinary Kan uniformization is required.

## 3. Verification evidence: recorded and rechecked

The existing `FEFERMAN_SEMANTIC_VERIFICATION.md` is the primary historical verification report. Its older open-ZFC sentence refers to the extra object-language goal; it should not be read as a failure of the frozen categorical endpoint. Historical intermediate status comments remain unchanged.

| Lock | Evidence in the Codex archive | Scope/qualification |
|---|---|---|
| Independent Comparator | `verification-feferman-remaining-obligations/comparator/status.log`: exit 0; `comparator.log`: all kernels accepted, 'Your solution is okay!' | Separate fixture checks the consolidated statement; shares public lower-level predicates; not independent formalization of every definition and not a comparison against an arithmetized ZFC implication. |
| Lean kernel and trust zero | `checked/all-source-build.log`: build completed successfully (2660 jobs); 13 and 67 exact axiom reports in the two inventories | The endpoint's reported axioms are precisely `propext`, `Classical.choice`, `Quot.sound`. |
| Paranoid replay | `checked/paranoid.log`, `checked/script-run.log`, Comparator log | Recorded pass for unchanged semantic candidate. |
| External checkers | `checked/con-leche.log`, `con-ron.log`, `lean4lean.log`, `nanoda.log` | Recorded exit 0 for all four; Nanoda: no typechecking errors, one axiom pretty-printer error. |
| Reproducibility/integrity | `checked/clean-new-modules-replay.log`, `dependency-pins.log`, manifests | New modules rebuilt and exact export bytes reproduced; pinned dependency and unchanged baseline caches reused, not a fully independent cold rebuild of all dependencies. |

The seven-group executable semantic audit (`AuditFefermanSemanticGroups.lean`, `checked/semantic-groups.log`) recorded 27 reports and replayed all seven groups. This is proof-backed evidence for the specified groups and scope; not a certificate of every conceivable interpretation of Feferman's programme. The later first-order adequacy addendum has its own checked build, axiom and paranoid logs. Those addenda are not included in the earlier Comparator theorem's dependency statement.

Current independent checks, performed on the exact uploaded archive before packaging:

* Nine checksum manifests checked, totaling 110 entries (including overlaps): all pass. These include the frozen endpoint export and the independent fixture.
* Exact inventory match for 13 diagram, 67 remaining-obligation and 27 semantic-group axiom reports (107 total, including repeated declarations); no reported axiom outside the three standard Lean axioms.
* Nine pinned dependency revisions match the archived clean-tree log.
* A supplementary textual scan of the 222 local Lean files reachable by imports from the consolidated endpoint, finite-stage consistency and first-order adequacy roots found no `sorry`, `admit`, `sorryAx` or explicit new `axiom` declaration after approximate comment stripping. This scan is not a substitute for kernel auditing.

Fresh Lean replay was not performed: Lean/Lake are not installed in this execution environment. The checks above validate source and recorded evidence, not a new independent kernel run. No new proof scripts are claimed verified.

## 4. Reproducibility commands (optional final cold replay)

Run in a workspace with pinned Lean 4.36.0, the manifest's Mathlib dependencies and the required replay/export/checker tools installed. Use new output directories to preserve archived evidence. The Comparator requires working Bubblewrap support. Existing scripts have not been changed.

```bash
lake build MLEST.Feferman.Operational.RemainingObligations
bash scripts/check-feferman-remaining-obligations.sh verification-frozen-replay
bash scripts/check-feferman-semantic-comparator.sh verification-frozen-comparator
lake build MLEST.Feferman.Operational.AlgebraicRelationSemantics
lake env lean --trust=0 AuditFefermanSemanticGroups.lean
lake build MLEST.Feferman.Operational.FirstOrderAdequacy MLEST.Feferman.FiniteStageConsistency
lake env lean --trust=0 AuditFefermanFirstOrder.lean
lake env lean --trust=0 AuditFefermanZFCReference.lean
```

The omitted export may be regenerated by the remaining-obligations script; the archived expected checksum for the consolidated export is `046b5038384e318aed1e6299ddd40cf9cc9f663d4d1ed2705a8173e2bafc2386`. Historical export-checksum files are retained unaltered and will refer to absent files until exports are restored or regenerated. Do not edit the frozen specification or replace the final theorem by a weaker one to obtain a green result.

## 5. Publication decision

The checked theorem and its exact scope are sufficient as the formal core of a paper on a membership-raised reformulation. The ordinary relative-consistency proof belongs in the mathematical exposition. There is no reason to continue the internal-ZFC detour as a condition of publication. A fresh cold replay would strengthen reproducibility, not expand the mathematics. Do not claim a fully mechanized ZFC reduction, a solution to Ernst's unmodified problem, or unrestricted ordinary Kan extensions. All new claims beyond the checked scope would require separately identified evidence. The next step is a self-contained manuscript, not additional foundational modules.
