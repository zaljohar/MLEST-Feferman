# Numerical axiom witnesses and proof certificates

This addition supplies executable axiom-number generators for ZFC and
strengthened MLEST. The generators take a natural-number witness.
They decode that witness, check the schema conditions, generate its
closed sentence and encode the sentence. The strengthened-MLEST
generator covers all original axiom families, the named arithmetic
laws with common witnesses, fixed-container comprehension and
represented Choice. The ZFC generator covers the fixed axioms and
Separation and Replacement.

## Correspondence

* `translateCode_eq` identifies the executable open-formula
  translation with the earlier reference translation. The singleton
  quantifier constructors are executable.
* The executable closure orders free variables by their numeric slots.
  The earlier closure uses an arbitrary finite enumeration. Lean
  verifies that the two resulting presentations have exactly the
  same models via `effectiveMlest_models` and `effectiveZfc_models`.
  These statements express equality of model classes. They leave open
  a syntactic proof transformation between the presentations.
* `mlestAxiomNumber_iff` and `zfcAxiomNumber_iff` verify that the
  generators enumerate exactly the numbers of axioms in the new
  presentations. The verifier consumes the axiom witnesses along with
  the proof code, proof depth bound, and conclusion number. It uses
  executable axiom checks in place of the ambient theory membership
  predicate in the earlier checker.
* `verifyMlest_iff` and `verifyZfc_iff` establish soundness and
  completeness against the repository's calculus for those
  presentations. `effective_fragment_depth` transfers every finite
  fragment of the effective MLEST presentation to one sufficiently
  deep stage.

## Evidence and limits

See `verification-feferman-axiom-numbers/` for the build, trust-zero
and paranoid logs, and the independently checked endpoint export.
The execution audit checks rejection of an out-of-range ZFC axiom
index and of a represented Choice instance below its permitted grade.
The inherited natural-number formula encoding can grow very large
even on short sentences. A runtime attempt on a valid Extensionality
instance was stopped during code generation, so the rejection tests
do not establish practical performance for positive cases.

The original consolidated theorem is unchanged. These additions
supply executable syntax and proof checking for model-equivalent
presentations. They do not yet represent the checker and stage
construction in the object language of ZFC or provide an internal ZFC
derivation of the finite-stage theorem. The requested formal
ZFC-relative consistency implication remains open.
