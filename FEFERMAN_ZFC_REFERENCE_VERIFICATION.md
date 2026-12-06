# ZFC syntax and finite-stage consistency

This addendum adds a ZFC axiom presentation and a second proof of
syntactic consistency of the strengthened MLEST reference theory.
The consolidated candidate and the checked first-order bridge are
unchanged.

## ZFC axiom presentation

`MLEST.Feferman.ZFCReference.theory` uses the membership relation
at index 1 in the existing reference language. It includes the
finite axioms and the Separation and Replacement schemas, with
arbitrary finite parameters universally closed. Choice is stated
for pairwise disjoint families of nonempty sets. Other membership
symbols of the ambient language are unused by these axioms.

`theory_fidelity` identifies sentence satisfaction with the explicit
membership laws and schema semantics. The two schema proofs check
parameter closure and lexical binding. The presentations use one
argument slot for Separation and two for Replacement. Any further
free parameters can be written as parameter terms. The proof
calculus is the existing reference calculus, and `Consistent` is
nonderivability of bottom in that calculus with the new axiom set.

## Finite-stage proof

`Logic.finite_support` extracts a finite list of axiom sentences from
any derivation. `finite_fragment_depth` finds a depth at and above which
every strengthened stage satisfies that list, provided that the
sentences belong to the strengthened MLEST reference theory.
The proof checks all axiom families, including finite conjunctions
with common arithmetic names and the added comprehension and Choice
schemas. `unlimited_reference_consistent_via_finite_stages` rules out a
contradiction using one sufficiently deep stage and first-order
soundness. It avoids the final ultraproduct of all depths. The existing
consolidated model theorem retains the ultraproduct construction.

## Verification scope

The new modules were built and audited under the pinned Lean version.
See `verification-feferman-zfc-reference/` for build, trust-zero and
paranoid replay logs. Previous Comparator and independent checker
results concern the unchanged consolidated candidate. No fresh
Comparator or external export replay is claimed for this addendum.

The finite-stage construction still has to be expressed as an
object-language ZFC theorem with a verified derivation. Its
arithmetized proof-checking connection to the consistency predicates
also remains open. The two additive results identify the source
theory and eliminate the final ultraproduct from the consistency
proof, but the Lean development does not yet establish Con(ZFC) ⇒
Con(strengthened MLEST) by a formal reduction.
