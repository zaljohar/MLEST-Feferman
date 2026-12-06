# Feferman continuation — represented Freyd theorem

**UNCOMPILED PROOF SOURCE.** This continuation uses the actual
`MLEST_Feferman_Naturality_Checkpoint_UNVERIFIED.zip`, not just its earlier
summary. It adds four operational modules without changing the older files.

## Main mathematical argument

Fix an actual represented functor G:D→B and b∈B. A solution family is an
exact finite-grade collection of pair labels (a,u), with u:b→G(a), weakly
initial in the comma category. Take the product p of the a's, with exact
represented ternary projection graph; assume G preserves this product. The
family of u's is itself a represented cone, constructed by comprehension
one grade above the solution family. Preservation supplies v:b→G(p), and
composition with the product projections proves (p,v) weakly initial.

The endomorphisms of (p,v) are collected by level-three comprehension,
using the finite predicate Hom_D(p,p,h) and G(h)v=v. Let e:z→p be their
joint equalizer against the identity, preserved by G. Then v lifts to
j:b→G(z). The equalizer is monic by its universal property. Weak initiality
supplies r:(p,v)→(z,j). Since er is a comma endomorphism, ere=e; monicity
implies re=1. For any comma endomorphism f of (z,j), the comma endomorphism
efr of (p,v) satisfies efre=e. Hence ef=e and f=1. Finally, if g,h are
parallel arrows from (z,j), a preserved binary equalizer lifts j to a comma
object (q,k). Weak initiality and e give an arrow (z,j)→(q,k); composing
with the equalizer gives an endomorphism of (z,j), hence the identity.
Consequently g=h. Existence of arrows from (z,j) follows by composing e
with the weak-initial arrows from (p,v). This gives an initial comma
object, equivalently a universal arrow.

The universal-arrow predicate is a finite L2 predicate. RC at level three
selects representatives for all b. Comprehension at level four supplies
exact object, arrow, unit and hom-correspondence graphs. The adjoint's
arrow on v:b→b' is the unique f with G(f)u_b=u_b'v. Uniqueness and the
category laws prove the functor identities/composition. The same equation
is unit naturality. The hom-correspondence graph contains (b,a,f,u) with
G(f)u_b=u and f:L(b)→a. Its forward uniqueness is functionality of G and
composition; backward uniqueness is the universal arrow. Associativity
and the functor equations prove naturality in both variables.

## New modules

* `Operational/FreydExistence.lean`: actual comma factor laws, represented
  solution-family product and preserved product hypothesis, endomorphism
  family, joint equalizer monicity and preserved lifting, preserved binary
  equalizers, initiality and `freyd_universal_arrows`.
* `Operational/FreydAdjoint.lean`: actual exact functor graph laws,
  `AdjUnitLaw`, a single represented four-coordinate hom graph, both
  directions of the hom bijection and both naturality equations;
  `represented_freyd` has no universal-arrow-existence assumption.
* `Operational/FreydSmallness.lean`: `IndexSmall` relative to a represented
  reservoir using a finite-grade injection. Comprehension proves closure
  under represented subsets. The comma endomorphism collection is small
  by local smallness of D. `SmallFreydHypotheses` specifies the actual
  preserved small products and equalizers used in the argument;
  `freyd_limits_of_small` connects these conditions to `FreydLimits`.
* `Operational/FreydCheckpoint.lean`: `HasRepresentedFreyd` packages all
  exact graphs, functor and unit laws, both unique hom correspondences and
  their naturality. `all_grade_represented_freyd` uses the grade view.
  `strengthened_model_with_represented_freyd` retains the prior left/right
  directed Kan and category constructions on the same strengthened model.

## Exact scope and limits

The small-limit hypotheses are the explicit diagram-specific parts of
completeness and continuity needed by the proof. They are not axioms of
MLEST and do not assume an adjoint or universal arrows. This is not yet a
formal theorem deriving these hypotheses from a separately developed
uniform language of arbitrary small diagram limits. The reservoir need
not be completely uniform. No fixed bound on the finite grades of the
solution families or products is assumed. The external grade
quantification is not represented as an object-language all-grade set.

The source is not compiled. The exact code-level arguments are proof
scripts pending elaboration and kernel verification. General finite
signature structure categories, a separate all-small-diagrams interface,
and the consolidated Feferman endpoint including indexed products,
quotients and Yoneda remain outstanding. The strengthened existence proof
and all prior new modules also still require compilation. No new five-lock
or seven-audit result is claimed. No ordinary Kan uniformization,
saturation, ETCS, or extra topos requirement is introduced.
