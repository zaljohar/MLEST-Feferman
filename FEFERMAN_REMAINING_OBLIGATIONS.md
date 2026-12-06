# Remaining-obligations source checkpoint (UNVERIFIED additions)

## Frozen scope and provenance

The kernel-checked Codex archive is the baseline. The earlier additive
`CommaDiagram` / `CommaCocomplete` bridge and the eight new modules
listed below have not been compiled in this environment. No prior source,
proof export, manifest or verification report has been replaced. Do not
infer that the prior 233-declaration audit covers these additions.

The intended endpoint is a single membership-raised model, not ordinary
unlimited category theory. No ordinary Kan uniformization, complete
uniform reservoirs, saturation, ETCS, or additional topos construction is
required. No new membership-language axiom is added in this patch.

## A. Precise categorical bridge for Freyd

The checked theorem `small_freyd_of_products_equalizers` reduces the
adjoint theorem to small products and binary equalizers preserved by G.
For genuine completeness one must quantify over every finite grade of
represented cones, not just a single stage as in the graded Kan theorem.
`GeneralLimitInterface.lean` specifies a `DiagramCode` with separately
specified source and map grades and an exact represented category and
functor (`DiagramValid`). The target category is read at level two. Its
actual arrows are not replaced by external functions. The comparison
cone may be represented at any finite grade >= 2. The image-cone
predicate reads G on the object and arrow values; graph composition at a
higher finite grade gives a code for the image diagram and image cone.
The preservation clause is the lifting and uniqueness property for these
image legs. It does not impose a common grade on all diagrams.

`DiscreteLimitBridge.lean`: on a tagged index collection E_r(s), construct
the discrete category with object and arrow container s, all three unary
structure graphs the identity on E_r(s), and composition (x,x,x) for
x in E_r(s). FCC at r suffices for these graphs. The diagram sends index
[a,u] to a and its identity to the actual identity of a. These maps read
fixed containers. The exact ternary family components [a,u,v] are
interchanged with binary components [[a,u],v] at the same grade by the
previous comma graph reindexing lemmas. In a discrete category the
naturality equation follows from the identity law, and hence these two
cone notions are equivalent. The mediator equation is identical after
reindexing, even across two different finite grades. This proves the
product and image-product reductions, both directions where needed for
continuity. The shape is small by the original injection for s.

`ParallelLimitBridge.lean`: use four distinct labels in the chosen size
reservoir. The first two are vertices and identity arrows, and the last
two are parallel arrows. The complete composition table has six entries:
(0,0,0), (1,1,1), (l,0,l), (r,0,r), (1,l,l), (1,r,r), in (second,
first,result) order. The finite-set and finite-table lemmas give genuine
codes. Objects and arrows inject into the reservoir by inclusion. A
cone on a parallel pair f,g:a->c is exactly (k:x->a,w:x->c) with
f k=w=g k. Conversely this pair has an exact finite graph. Its second
component is forced by its first. The unique mediator of the diagram
limit thus gives the equalizer mediator, and conversely. Applying G to
the composition equation forces the second component of an image
mediator as well, giving the required image equalizer property. The
assumption of four distinct members of the smallness reservoir is an
explicit size convention, not a new theory axiom; without sufficient
finite capacity the general small-limit hypothesis need not cover the
parallel-pair shape. It is automatic for an infinite reservoir in the
usual sense. The old product/equalizer Freyd theorem remains available
without this convention.

`general_small_limits_to_freyd` composes these reductions with the
checked generating-limit theorem. `HasGenuineSmallFreydBridge` records
the resulting implication, keeping local smallness and the represented
solution-family condition explicit. The existing `HasRepresentedFreyd`
field gives the actual adjoint and hom-correspondence graphs. No claim
that every category is complete or every functor continuous is made.

## B. Translation of ordinary finite algebraic syntax

* `AlgebraicFormulaTranslation`: original first-membership pair and
  second-membership graph atoms, fresh bound-variable allocation,
  graph-normal connectives, quantifiers guarded by the carrier, and
  translation into `MLEST.Formula` with a below-level-3 proof.
* `OrdinaryAlgebraicSyntax`: nested terms and finite coordinate-labelled
  argument lists; operation symbols carry their declared input and output
  coordinates. Equality, relation atoms, negation, conjunction,
  disjunction and guarded existential/universal quantifiers are handled.
  Implication and biconditional are expressible using these connectives.
  The compiler recursively existentially binds intermediate operation
  values, rather than substituting into an external satisfaction oracle.
* `AlgebraicValueSemantics`: well-formedness checks the symbol metadata
  and that each declared coordinate appears exactly once; unique term
  values are derived from the actual finite tuple graph and the
  checked `MixedValid` operation graph axiom. Constants are empty-input
  operations. The relational application uses tuples on exactly the
  declared coordinate set. The carrier-valued valuation is explicit.
* `AlgebraicClosedFormulas`: free-variable lists, independence of closed
  sentences from the initial ambient valuation, and represented model
  categories via the checked mixed-model category construction.
  `WellFormed` and `Closed` are syntactic premises, not assumptions that
  the satisfaction predicate is representable. This applies to each
  ordinary finite first-order sentence over the finite encoded signature;
  arbitrary external semantic predicates and infinitary sentences are
  not covered. Finite theories reduce to a finite conjunction. Infinite
  theories require a separately specified uniform syntactic encoding.

For a standard finite signature, name its distinct symbols and coordinate
positions using finite labels, encode each coordinate set by the already
checked `finite_second_rep`, and encode the symbol/operation tables by
`finite_mixed_signature`. A standard term gives a labelled argument list
by assigning each syntactic argument its declared coordinate. This is a
mathematical description of the encoding; a separate independent
standard first-order library syntax-to-this-syntax adequacy theorem is
not claimed. The new Lean compiler uses its explicit labelled syntax as
input. Any remaining source elaboration or syntax-adequacy issue must be
resolved during semantic review, not hidden behind a weaker endpoint.

## C. Common-model endpoint

`feferman_semantic_candidate_model_exists` constructs the additive
`FefermanSemanticCandidate` from the actual model of
`FefermanDiagramCandidate`, retaining all its fields and supplying the
new general Freyd bridge, ordinary algebraic semantics, and closed model
categories at every operational grade view. Its conjunction with
`unlimited_reference_consistent` is
`feferman_semantic_candidate_and_consistency`. The latter existing
consistency proof is not a theorem about ZFC derivability.

## D. ZFC-relative consistency: mathematical route and formal boundary

The checked membership-only consistency result is stronger than a mere
conditional assertion that a model would be sound: it constructs a
model and proves nonderivability of bottom in the repository's explicit
calculus. It is nevertheless a theorem in Lean's foundations, not an
encoded ZFC-to-MLEST consistency reduction. A direct set-theoretic proof
uses only set-sized objects and the usual ZFC model theory:

1. The first-membership seed has a countable set of labels, finite
   extensions and one universal extension. Its numeral sequence gives
   the standard arithmetic seed. The initial countable-stage reservoir
   construction uses countable elementary hulls inside set-sized
   two-sorted structures, finite-support ultrapowers/shift on a set of
   indices, the represented assignment of reservoir sets to labels,
   and the named arithmetic interpretations. In ZFC all these are
   set-sized constructions. The selectors in `SecondChoice.lean`
   exist in the full two-sorted structure by Choice and transfer to
   its elementary reservoirs. The shift and assignment then transfer
   their exact graph property to level two.
2. At successor depth d, choose an injection from the countable carrier
   into omega and temporarily interpret symbol d+1 by the induced order.
   The enlarged elementary structure retains definable minima and
   separation of different labels, not external well-foundedness of
   the enlarged order. Enumerate the subsets definable by finite
   formulas of this enlarged language with finite parameters. This
   family is countable. It contains the lower-language readouts and is
   closed under formulas with fixed named reservoir predicates, by
   finite substitution. Definable least witnesses give selector
   closure. Freshness of infinite extensions comes from the elementary
   enlargement with its marked old copy. The protected matching
   reserves the required uniform labels and matches the remaining
   countable labels and reservoir extensions by the original alternating
   construction. Only now overwrite d+1 with the new membership.
   `OrderedAdvance.lean` and `ModelAssembly.lean` retain the lower laws,
   named witnesses and FCC/RC instances. This uses ordinary countable
   enumerations and recursion, not inaccessible cardinals.
3. Choose a sequence of these finite-depth models. This is legitimate
   in ZFC: the countable stage carriers can be recoded by subsets of
   omega, and hence choices can be made from a set of codes. Choose a
   nonprincipal ultrafilter on omega. Form the set-sized ultraproduct
   (not a union or direct limit). Each fixed finite formula and fixed
   schema instance holds from a finite stage onward; Los's theorem
   transfers it. The original common arithmetic witnesses are taken
   as sequences in the same ultraproduct. The result satisfies the
   full membership-only reference theory, FCC and represented Choice.
4. Ordinary first-order soundness applied to each finite proof gives
   consistency of the reference theory. Since the language, axioms,
   proof predicate and satisfaction relation are set-coded by finite
   syntax and recursion, the above construction is intended as a ZFC
   proof of model existence and soundness. Thus the usual
   metamathematical implication Con(ZFC) => Con(reference theory)
   follows from that ZFC proof. No inaccessible cardinal is invoked.

This is the set-theoretic proof outline with its exact construction
correspondence, not a verified translation of the Lean proof into a
formal ZFC calculus. To certify a literal formal relative-consistency
reduction, encode ZFC derivations and reference-theory syntax, establish
that the construction is derivable in ZFC (including the base shift and
all uniform schemas), and use the appropriate arithmetized soundness/
proof transformation. Merely replacing a theorem of Lean by the words
"ZFC proves" is not sufficient. This formal reduction remains OPEN.
No fake ZFC predicate or new axiom has been introduced to hide it.

## E. Comparison with Feferman and Ernst

References:
* S. Feferman, Foundations of Unlimited Category Theory: What Remains
  to Be Done, RSL 6 (2013), 6–15, doi:10.1017/S1755020312000111.
* M. Ernst, The Prospects of Unlimited Category Theory: Doing What
  Remains to Be Done, RSL 8 (2015), 306–327,
  doi:10.1017/S1755020314000495.
* W. H. Wheeler, Unlimited Category Theories for Mathematics are
  Inconsistent (2023), arXiv:2301.10952 (exposition of Ernst).

Feferman's unqualified R1/R2 demand all structures and functors without
restriction; R3 includes general indexed products and canonical
quotients. Our replacement is explicitly grade-relative. Even though
Cat_2 literally contains its own code, it collects exactly grade-two
category/functor codes. A raised category of reflexive-graph structures
collects structures and maps at its specified input grade, not all
finite-grade maps at once. Products and function/section classifiers
raise the grade of their collective evaluation graphs. The Kan
correspondences are directed-tail universal properties. These are
changes to the unqualified premises, not a proof of the original
inconsistent programme. Ernst uses the unrestricted category of
reflexive graphs and constructions in that category to obtain a
Cantor-style contradiction; a single all-grade category closed under
those constructions is not supplied by the membership-raised endpoint.

The exact formally checked diagonal boundary in this repository is
`no_same_grade_classifier`: for a fixed grade r >= 2, there cannot be
P,E such that every extension E_r(d) has a classifier p in E_r(P) with
E_r(d)(x) iff Bin_r(E,p,x). Indeed FCC forms the diagonal extension
{x in_r P : not Bin_r(E,x,x)}, and a classifier of that extension yields
Bin_r(E,p,p) iff not Bin_r(E,p,p). A higher-grade evaluator avoids this
contradiction because the resulting diagonal extension need not be one
of the original grade-r extensions. This is an explicit verified
restriction and not an independent Lean formalization of Ernst's full
argument. The primary Ernst full text was not available for inspection
in this run; a complete premise-by-premise formal comparison remains
open. The comparison here is at the level of the modified requirements.

## F. Verification and exact stopping point

Run `bash scripts/check-feferman-remaining-obligations.sh` in the pinned
Codex workspace. It checks the frozen manifests and the new files, then
compiles the earlier comma bridge and the eight new modules in dependency
order, audits the new declarations, and requests paranoid replay and
export. It does not certify the independent Comparator or external
checkers automatically. Use the existing reviewed replay workflow for
the baseline, then independently freeze the semantic-candidate statement
and check the new export with all supported checkers. Do not regenerate
an independent statement fixture from the implementation and call it
independent. Do not overwrite the old reviewed audit evidence.

Current status: all new code is an uncompiled proof draft. Lean and Lake
are absent here and official release acquisition failed. No new lock
has passed. Static scans and manifest checks are not kernel verification.
The formal ZFC reduction, independent statement Comparator, clean
reproducibility, full semantic certification and independent formal
comparison with Ernst remain outstanding. The intended categorical and
algebraic bridge proofs are present as source, not yet established as
kernel theorems. Codex must compile and repair them without weakening the
frozen definitions, and flag any genuine mathematical flaw. Do not add
unrelated requirements or count new lines as verification progress.
