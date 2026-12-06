# MLEST–Feferman: algebraic signatures, generating limits, and combined candidate

Starting point: `MLEST_Feferman_Structure_Checkpoint_UNVERIFIED.zip`.
Additive checkpoint, 5 December 2026. All prior files are preserved.

## New mathematical source

1. `AlgebraicSignature.lean`: a mixed signature has an exact relational
   signature table and an exact operation metadata table. Tuple restriction,
   composition and extensionality prove the converse operation homomorphism
   law. Input coordinate sets and their distinguished output coordinate are
   disjoint. Empty input handles constants. The category of all mixed
   structures has its six category fields at the next grade, and its actual
   arrow labels satisfy the mixed relation/operation homomorphism predicate.
2. `SmallLimitInterface.lean`: arbitrary tagged small families have the
   general product hypothesis, independently of any solution family. Binary
   equalizer existence and preservation are stated separately. Tagging an
   endomorphism index collection by its vertex preserves smallness via an
   exact represented injection. Take the product of copies of the vertex
   indexed by its comma endomorphisms. The two maps to this product have
   components h and identity respectively. Their binary equalizer is the
   joint fixed-point equalizer. Exact constant component cone graphs and
   product uniqueness prove the universal property, including preservation
   by G. Thus the special joint equalizer used in Freyd is no longer an
   independent hypothesis when using the generating-limit interface.
3. `FiniteSignatures.lean`: finite lists of actual symbol/coordinate and
   operation metadata entries have exact grade-two graph representations
   by first finite sets and membership raising. It constructs mixed model
   categories filtered by an actual finite formula; the filter is formed
   syntactically as a conjunction, not by comprehension of arbitrary Lean
   predicates. Well-formed coordinate and uniqueness conditions are explicit.
4. `SetOperationsEndpoint.lean`: canonical quotient projection, kernel
   equivalence, factorization of a compatible map at any finite grade, and
   uniqueness of the mediator as a graph readout on the quotient. Quotient
   classes retain their grade; Q and the projection are at r+1. A mediator
   for a grade-k graph is at max(r,k)+1. Indexed product of a flat grade-r
   allowed-pair family has grade-(r+1) section collection and grade-(r+2)
   evaluation. Choice supplies a section when every index has an allowed
   value. Uniformly represented input families factor by slicing their
   exact flat graph. These products are grade-relative, not all-grade
   unrestricted products.
5. `FefermanCandidate.lean`: explicit common-model candidate with 18 named
   fields. It includes strengthened membership axioms, self-containing
   Cat2, arbitrary-grade category and functor categories, mixed structure
   and model categories, both R3 set operations, represented Yoneda, Freyd
   with its generating-limit reduction, both directed-tail Kan constructions,
   and a same-grade diagonal impossibility. The model-existence proof calls
   the earlier proposed strengthened model construction; no existence of
   that model is inserted as a new hypothesis. The generic naturality lemmas
   `kan_post_direct` and `kan_pre_direct` apply to each operational view via
   `grade_view_model` and are separately in the cumulative audit inventory.

Endpoint: `MLEST.Feferman.Operational.feferman_candidate_model_exists`.

## Scope and remaining obligations

* All new proofs, including strengthened model existence, are UNCOMPILED.
  Static integrity checks do not establish Lean elaboration or soundness.
  Fresh kernel checks, five locks including independent statement fixture,
  and seven semantic audit groups remain outstanding. Historical logs are
  retained only as evidence for their original statements.
* Freyd uses the standard generating hypotheses of small represented
  products and binary equalizers, with their preservation. The equivalence
  to a general all-coded-small-diagram completeness/continuity formulation
  is not established here. The new proof derives its specific joint
  equalizer from the generating hypotheses rather than assuming it.
* Mixed signatures use well-formed represented coordinate labels. The
  source does not claim a separate translation of every external first-
  order algebraic term/formula or concrete group/ring/topology example.
  Additional axioms are filtered by actual finite membership-language
  formulas. No unproved general translation is hidden in the endpoint.
* The graded Kan theorem assumes grade-relative pointwise colimits/limits
  on a common finite tail. A general small-comma-diagram theorem deriving
  these hypotheses from a standard smallness convention is separate. As
  agreed, no ordinary arbitrary-grade-to-single-functor uniformization
  theorem or additional topos target is asserted.
* The same-grade diagonal theorem is not a formalization of the entirety
  of Ernst's impossibility proof. The candidate is a graded reformulation
  rather than a claim that the original unrestricted programme is consistent.

## Verification

Run `bash scripts/check-feferman-candidate.sh` in the pinned repository.
It checks the new source manifest, builds the candidate and invokes Lean
with trust zero on the cumulative axiom inventory if Lean and Lake are
available. This is not itself the five-lock/seven-audit certification.
