# Feferman continuation — naturality, raised functor categories, right Kan merge

**UNCOMPILED PROOF SOURCE.** This additive continuation starts from the
actual `MLEST_Feferman_Directed_Kan_Checkpoint_UNVERIFIED.zip` archive. The
previously inaccessible `MLEST_Feferman_Hour01_UNVERIFIED.zip` was available
in this session. The two branches are merged without modifying the 589
files of the directed checkpoint or the 522 original verified files.
Three conflicting Hour01 audit/root/manifest versions are preserved under
`verification-feferman-hour01/original-branch/`; they are not active
manifests for the combined tree. The original Hour01 report, attempt log,
and RightKan.lean source are copied verbatim. A new manifest/audit root
covers the combined new files.

## New source (seven modules, 1,085 lines)

* `Operational/RaisedFunctorCategory.lean`: flattens the lower-grade
  functor, restriction and triangle predicates to finite formulas. Raised
  comprehension constructs all six fields of a category one level above
  the input grade. The category-law proof reuses the original concrete
  cylinder geometry, exact restriction, pair/triple filler and gluing
  theorems, rather than assuming a new same-grade global table. The
  endpoint `all_grade_functor_categories` applies the construction in every
  finite grade view. Objects are exactly the grade-r functors; arrows are
  exactly the grade-r cylinder-coded transformations as in the original
  manuscript. This does not assert a single category collecting all finite
  grades, an evaluation morphism, or that every structure category exists.
* `Operational/NaturalReadouts.lean`: finite exact binary-graph witnesses;
  typed relational functor maps and natural transformations; finite-code
  closure under vertical composition and whiskering; pointwise typing,
  unique totality, naturality, associativity, and whisker-composition laws.
  The comprehension instances mention the actual represented graph
  parameters, not arbitrary external predicates.
* `Operational/KanNaturality.lean`: bridges `StageRep` and
  `RepresentedAlong` to exact finite natural graph readouts; represented
  postcomposition at every stage and on the unit readout; represented
  precomposition for a change of source diagram. `read_postcompose_eq` and
  `raise_postcompose_eq` state the commuting equations for the unit and
  transition maps, respectively.
* `Operational/KanNaturalityLimit.lean`: maps of the external direct-limit
  quotients, characterized uniquely by their readout. `kan_post_direct`
  identifies the actual same-stage representative after postcomposition;
  `kan_pre_direct` supplies a representative at a possibly higher grade
  for the contravariant source-diagram map. The external mapRead operation
  satisfies identity, composition, and uniqueness laws. This is not an
  assertion of an internal all-grade code.
* `Operational/NaturalityLaws.lean`: finite representation of identity
  graphs, identity naturality, left/right identity equations, whiskering
  of identities, and pre/post interchange and composition at the graph
  readout level. These complement the mapRead coherence lemmas. They do
  not assert a new globally coded functor of arbitrary-grade systems.
* `Operational/TailRightKan.lean`: imports the actual Hour01 right-Kan
  source; original-direction counit and transition equations; reversal
  equivalence for typed stage transformations and functor laws; directed
  right Kan universal property on an arbitrary finite tail.
* `Operational/NaturalityCheckpoint.lean`: `HasTailRightKan` packages
  selection, exact right stage functors and counits, represented
  transitions with original-direction naturality, and the graded
  bijection. `strengthened_model_with_two_sided_tail_kan_and_functors`
  combines the left/right tail-directed Kan results and arbitrary
  finite-grade functor categories on the same strengthened model with all
  previous common-model properties. Naturality is stated by separate
  general theorems for every `GraphModel`, applicable to the grade views
  of that model. The consolidated checkpoint is not yet the complete
  Feferman programme.

## Verification actually performed

`bash scripts/check-feferman-naturality.sh` verified the 10 new source and
script hashes and exited 2 (`BLOCKED: pinned Lean/Lake missing`). An attempt
at the official Lean 4.36.0 GitHub release failed with curl exit 6 (DNS).
See `verification-feferman-naturality/attempt.log`,
`toolchain-download-attempt.log`, and `static.json`. The audit file inventories
78 new/merged declarations; its `--trust=0` execution was not possible.
Static admitted-proof marker scans of the new and merged source had no
matches. Byte comparisons preserve every original and preceding checkpoint
file; all Hour01 bytes are retained in the working tree or branch evidence.
These checks do not establish successful Lean elaboration, soundness of the
new proof scripts, or any new independent kernel certification.

## Remaining obligations

* Elaborate and fix the entire new proof dependency graph, including
  strengthened model existence, on the pinned toolchain. No new theorem
  is kernel-verified yet; no independent Comparator or fresh five-lock or
  seven-audit certification is claimed.
* Complete general finite-signature structure-category construction,
  including the explicitly stipulated represented topology/set operations.
* Complete represented Freyd: derive universal arrows from the actual
  represented completeness/continuity and solution-family hypotheses;
  prove the selected adjoint functor laws and represented hom-bijection
  naturality, not just existence of individual universal arrows.
* Consolidate indexed products, canonical quotients, Yoneda, Freyd, the
  two-sided graded Kan theorems and their naturality into one exact
  common-model endpoint. The endpoint must not hide model existence or
  representation obligations as hypotheses.
* Audit semantic fidelity to the membership-raised reformulation of
  Feferman's requirements and Ernst's diagonal restriction. This is not
  a proof of the inconsistent original unrestricted programme. Ordinary
  single-code Kan uniformization, saturation, ETCS and extra topos goals
  remain outside the agreed scope.
* Prepare independent statement fixture and run all fresh verification
  locks and seven semantic audits against the actual final theorem.
