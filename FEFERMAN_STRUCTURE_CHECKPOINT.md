# Relational structure-category checkpoint — uncompiled

Starting point: `MLEST_Feferman_Freyd_Checkpoint_UNVERIFIED.zip`.
This additive checkpoint keeps all earlier files unchanged.

## Mathematical construction

A signature is a fixed exact graph whose values are represented coordinate
sets. Each relation tuple is itself an exact map from a coordinate set into
the structure carrier, including empty-coordinate tuples. A structure code
is the first pair (carrier, relation table), and a morphism code is the
first triple (source structure, target structure, represented carrier map).
The table has only well-typed symbol/tuple pairs. A homomorphism preserves
relations after composition of tuple maps with the carrier map. Fixed-
container comprehension gives actual identity and composite maps at grade 2.
The intermediate tuple image is constructed by the same graph composition
operation; associativity and identity follow by graph extensionality and
first-pair injectivity. Finite L2 comprehension collects the six category
fields at grade 3. All ten clauses of CatLaws are addressed in the source.
The existing grade view yields this construction at any fixed grade r>=2,
with result at r+1. This includes relational signatures of finite arity,
without a restriction on the cardinality of a structure carrier.

FullSubcategory provides a reusable same-grade construction using a fixed
represented object filter. The relational-models theorem uses actual finite
L2 formulas as filters: comprehension first represents the formula's
extension at level 3, and the full subcategory is then constructed at level
3. No comprehension over arbitrary external predicates is assumed.

FunctionalSymbols formalizes the totality and uniqueness predicate of an
operation presented as a relation with input coordinate set I and one
output coordinate o. A relation-preserving map sends every represented
input-output tuple to the correct target output, provided the target's
operation predicate holds. A category satisfying the single-symbol
condition is a represented full subcategory. This is only the forward
homomorphism law: the converse and the uniform translation of arbitrary
finite function/constant signatures and equational theories remain open
at the formal-source level. No claim about all topological spaces is made.

StructureCheckpoint packages the relational and full-subcategory results
on the same strengthened model as the prior Freyd and two-sided graded
Kan checkpoints. It is not the final comprehensive Feferman theorem.

## Remaining work

* General small-diagram completeness/continuity interface for Freyd;
  derive its explicit preserved product and equalizer hypotheses and
  formally connect relative smallness to the standard Kan hypotheses.
* Converse functional-symbol homomorphism law, arbitrary finite-signature
  operation and constant interpretation, and concrete structure examples.
* Final common-model endpoint including exact raised indexed products,
  quotient and projection, Yoneda, and all agreed graded requirements.
* Compile all new modules with pinned Lean 4.36.0 and Mathlib; resolve
  actual elaboration failures. Fresh five-lock and seven semantic audits,
  independent statement fixture and soundness/consistency certification.

All new declarations are uncompiled proof scripts. The source scan is not
kernel evidence. No ordinary Kan uniformization or extra topos target has
been introduced. Original verification evidence applies only to its
original scope.
