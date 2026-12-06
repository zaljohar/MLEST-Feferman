# MLEST–Feferman: small comma indices and graded Kan existence

Status: UNCOMPILED proof source. Additive continuation of
`MLEST_Feferman_Candidate_Checkpoint_UNVERIFIED.zip`.

## New proofs

* `CommaSmallness.lean`: `small_dependent_pairs` proves closure under
  dependent pairs using an actual represented injection of the base
  collection, represented injections of individual fibers at a common
  finite witness grade, and an actual represented embedding of the
  reservoir's square. The selector is obtained from represented Choice
  applied to a first-order formula, not by importing an external family
  of arbitrary Lean functions into the model. The injection of the
  dependent collection has an exact binary graph at a finite grade.
* `small_comma_objects` and `small_comma_arrows` apply the construction
  to the object labels `(a,u)` and arrow labels `(f,u')` of `(K ↓ b)`.
  The target object of `f` is read from the represented source category.
  The source leg of the comma arrow is determined by `u = u' K(f)`;
  `comma_source_unique` proves uniqueness with the original graph and
  category laws. Both collections are exact grade-three codes and both
  are small relative to the same represented reservoir.
* `SmallCommaKan.lean`: `raise_index_injection` changes the graph grade
  without changing its extension. `uniform_hom_small_of_bounded` uses
  an explicit uniform finite upper bound on the individual injection
  witness grades; it does not assume the same witness label in each
  hom fiber. `small_comma_colimit_tail` supplies the existing Kan
  colimit-existence hypothesis from smallness of the input category,
  bounded represented local smallness of the intermediate category,
  a represented reservoir-square embedding, and grade-relative
  cocompleteness for small comma diagrams. `has_size_based_left_kan`
  invokes the entire represented tail-directed system. The dual
  `small_comma_right_colimit_tail` transfers the pointwise existence
  hypothesis using the previously constructed represented opposites.
* `feferman_sized_candidate_model_exists` preserves all fields of the
  previous candidate and adds the left small-comma Kan endpoint on every
  operational grade view of the same model. Right existence is separately
  proved in source and combines with the previous right-Kan endpoint.

## Scope and outstanding mathematical work

1. The common witness grade of hom injections is explicit. We do not
   infer a common bound from mere external pointwise finite-grade
   representability. This is a bound on size witnesses, not a claim about
   uniformization of unrestricted colimits. A reservoir and its square
   embedding are explicit inputs; no general large completely uniform
   reservoir is assumed.
2. `SmallCommaCocomplete` is a restricted, code-level comma-diagram
   cocompleteness predicate. It is **not** yet derived from a general
   small-diagram cocompleteness predicate quantifying over arbitrary
   represented index categories and functors. Remaining: construct the
   six actual category fields of the comma category, the projection
   diagram, and prove the equivalence of its represented cocones and
   colimits with `CoconeAt` and `ColimitAt`. Then the general small-diagram
   cocompleteness interface can be applied. The analogous all-small-
   diagram completeness and continuity characterization for Freyd also
   remains. The original Freyd generating-limit theorem is preserved.
3. External algebraic formula translation, detailed comparison with
   Ernst, and any remaining semantic-fidelity issues in prior endpoints
   remain outside the new proofs. Ordinary Kan uniformization remains
   deliberately outside the agreed scope.
4. Every new theorem and all prior Feferman additions require Lean
   elaboration, trust-zero axiom reports, independent Comparator fixture,
   five locks and seven semantic audits. Old evidence is not proof of new
   endpoints. No additional axiom is declared in these two files.

## Verification

Run `bash scripts/check-feferman-small-comma.sh` with the pinned toolchain.
The script checks the new manifest and attempts the new endpoint build
and the cumulative axiom report. Its result is not by itself independent
five-lock/seven-audit certification.
