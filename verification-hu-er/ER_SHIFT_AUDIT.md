# Independent audit: finite-pattern Erdős–Rado shift

Status after mathematical and Lean review: the generic shift argument is sound, conditional on its explicitly stated finite-target partition proposition. `ERFilter.lean`, `ERHull.lean`, `ERCountable.lean`, and `ERCollection.lean` now compile with the project's pinned Lean 4.36.0 and Mathlib revision. `lake env lean --trust=0 AuditHUER.lean` exited successfully. This review does not discharge the separate large ground-array construction.

## Exact partition input

`SingleER I` says that every coloring of increasing tuples of a fixed finite arity into the natural numbers has a homogeneous increasing sequence of any prescribed finite length. Values of the coloring on nonincreasing tuples are immaterial. The zero-arity case requires only arbitrarily long finite increasing sequences.

The ordinary Erdős–Rado partition theorem supplies this on a sufficiently large ordinal in ZFC. A primary source sufficient without modern notation is P. Erdős and R. Rado, *A Partition Calculus in Set Theory*, Bulletin of the American Mathematical Society **62** (1956), 427–489, Theorem 39(i) and its corollary on printed page 470. The corollary states existence of a source ordinal for every finite arity, ordinal-indexed family of colors, and ordinal targets. Apply it to countably many pairs `(arity, finite target)`, take a cardinal above the countable supremum of the resulting ordinals, and then a successor if regularity is also needed by the ground-array construction.

Primary text: https://www.renyi.hu/~p_erdos/1956-02.pdf

The usual modern bound `(beth_(r-1)(aleph_0))^+ -> (aleph_1)^r_(aleph_0)` for positive finite `r` also suffices; consequently the proposed index ordinal `(beth_omega)^+` is adequate. The generic Lean argument needs only `SingleER`, not that particular cardinal expression.

## Finite families of colors

For a finite collection of colorings let `r` be the maximum arity. Encode the finite vector of colors of the corresponding initial segments of an increasing `r`-tuple into a natural number. Obtain a homogeneous increasing sequence of length `N+r`. A tuple of arity `d <= r` from the first `N` positions can be completed to an `r`-tuple with a common tail after those positions. Equality of the vector colors gives equality of the desired `d`-colors. This proves the simultaneous finite-family proposition from `SingleER`; no infinite simultaneous homogeneity is being assumed.

`finiteER_of_singleER` implements exactly this reduction. Its padding uses positions `N+d, ..., N+r-1`, which are valid and lie after all original positions. Unused positions in the tail cause no problem.

## Finite intersection property

Let `J = I^Z`. A finite set of requirements contains finitely many coordinate inequalities and finitely many assertions that a specified countably colored consecutive window has the same color at two integer starting positions. All coordinates involved lie in one finite interval. Simultaneous homogeneity supplies an increasing assignment on that interval satisfying every requirement, and values elsewhere can be filled arbitrarily. This yields the finite intersection property and an ordinary ultrafilter containing all the requirements.

`requests_satisfiable`, `generators_fip`, and `exists_pattern_ultrafilter` follow this construction. The potentially enormous family of all colorings is a set, so the ordinary ultrafilter lemma applies in ZFC.

## Translation of finitely supported functions

If `f : J -> Nat` depends on finitely many coordinates, enclose those coordinates in one interval and reconstruct a total assignment from the interval using a fixed filler. The value of `f` is independent of that filler. Therefore `f` can be encoded as one of the finite-window colorings, giving

`{v : f(v) = f(v shifted by k)} in U`

for every integer `k`. Applying this to characteristic functions proves that finite-coordinate predicates have the same truth value almost everywhere after translation.

This argument does **not** produce a translation-invariant ultrafilter on all subsets of `J`. The code correctly uses the resulting invariance only on finitely supported predicates. It also does **not** show that every natural-valued function is almost everywhere constant, or that `U` is countably complete.

## Elementary finite-support hull

The classes of all finitely supported functions form a substructure because the auxiliary language is relational. For the Tarski–Vaught criterion, an existential formula has only finitely many parameters. Choose a ground witness as a function of the tuple of their ground values, taking a fixed default when no witness exists. Composing this witness function with their finitely supported representatives remains finitely supported. Łoś's theorem then supplies the witness in the hull. The hull is consequently an elementary substructure of the full ultrapower.

Translation is well-defined on this hull because equality of two finitely supported representatives is a finitely supported predicate. Translation by opposite integers supplies inverse maps. The same argument applied to every formula on finitely many parameter functions proves elementarity of translation. No assertion about translating arbitrary full-ultrapower representatives is required.

## Countable ground fibers

For an externally countable subset `S` of the ground structure, choose an injective code into the positive natural numbers and use zero off `S`. If a finitely supported representative belongs to `S` on a large set, its code agrees with its translate on a large set. Positivity forces the translated value to belong to `S`; injectivity gives equality of the original values. Thus every element of the interpreted fiber is fixed by the shift.

Such an element can be a nonconstant ultrapower class. In particular, pointwise fixedness of an interpreted natural-number fiber does not imply that its natural numbers are externally standard. The existing source comments correctly record this distinction.

An apparent contradiction with moving index points would arise only if the ground index fiber itself were countable. The partition premise excludes that scenario: a countable `I` admits an injective one-coordinate coloring into the natural numbers and therefore cannot satisfy `SingleER I` for target length two.

## Countable reduction and scope

The elementary countable reduction uses an auxiliary relation coding the shift graph, thereby ensuring closure under the shift and its inverse. It retains all integer index points and the countably many named ground parameters. Its reduct interprets the original relations by restriction, so pointwise fixedness of the named fibers restricts to it. The named first-order transfer is only required for finite formulas using positive relation indices, exactly the part preserved after marking the shift at relation zero.

Although `fiberFixed` is stated for every relation index, including zero, this is not an error: the reduct is defined directly from the original relations, and that assertion uses only atomic truth by restriction and fixedness in the larger hull, not elementarity for the overwritten relation zero.

These constructions are generic. They do not construct a ground structure satisfying the MLEST assignment, small-subset closure, arithmetic, recursion, or exact composition-table laws. Those remain distinct obligations. An endpoint obtained by assuming those new laws must continue to display that assumption until the large array is actually built.

## Compiler repairs and axiom audit

The compilation repairs preserve the intended mathematics:

- `moveEmb` uses additive cancellation directly in place of a failing arithmetic tactic.
- `translate_ground` explicitly supplies its previously uninferred index type.
- Countable-fiber fixedness preserves its finite-support proof while choosing a support, avoiding a dependent rewrite transparency issue.
- The finite-tuple proofs explicitly simplify `Fin.snoc` or provide the needed tuple type annotation.
- `ERCollection` explicitly includes its existing `CollectionLaws` parameter in the two fixed-code theorems. The uncompiled source referenced this section variable only inside proofs, which Lean does not automatically add as a theorem premise. No new mathematical premise was introduced; this makes the already documented conditional premise explicit in the actual theorem types.

All sixteen declarations listed by `AuditHUER.lean` depend only on Lean's standard `propext`, `Classical.choice`, and `Quot.sound` axioms (the transfer theorem uses only `propext` and `Quot.sound`). No `sorryAx` or project-specific axiom appears in those reports. This does not remove the explicit `SingleER` and ground-law hypotheses from the theorem statements.
