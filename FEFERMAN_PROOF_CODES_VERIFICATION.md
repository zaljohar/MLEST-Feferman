# Numerical proof certificates for the Feferman consistency work

`MLEST/Feferman/ProofCodes.lean` adds reversible natural-number
encoding for first-order formulas using the pinned Mathlib syntax
encoding. Proof nodes store a rule tag, premise codes, and any
intermediate formula or variable annotations needed by the rule.
The executable checker takes a proof-depth bound, a finite numerical
axiom table, and a conclusion. Its singleton quantifier construction
is executable and proved equal to the original calculus's Mathlib
quantifier construction.

`check_iff_derivable` proves soundness and completeness of the checker
for an axiom-number test. `numericProof_iff` combines that theorem
with finite proof support. It gives equivalent numerical forms of
the existing ZFC and strengthened-MLEST consistency predicates,
with the finite table checked against the ambient axiom set.

The source constants are `zfc_consistency_numeric` and
`unlimited_consistency_numeric`. The previous finite-stage consistency
proof and the consolidated model theorem are unchanged.

## Verification

The new module built using the pinned Lean toolchain. The trust-zero
audit recorded the theorem dependencies and executed a sample
universally quantified reflexivity proof. The checker accepted that
certificate with enough fuel and rejected it with less fuel and
when submitted as a proof of bottom. Paranoid replay passed.
See `verification-feferman-proof-codes/` for these logs, the export
digest, and the independent checker reports. Previous Comparator
evidence still applies to the unchanged consolidated candidate.

## Remaining formal work

The numerical equivalence is proved in Lean. Membership of a number
in the ambient ZFC or MLEST axiom set is still specified by
`IsAxiomNumber` through the existing sentence predicates. No
object-language arithmetic representation theorem for those predicates
is claimed. The derivation inside encoded ZFC that applies the
finite-stage construction to an arbitrary coded proof also remains
open. Thus this addendum does not establish the formal relative
consistency implication.
