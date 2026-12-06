# ZFC justification of the strengthened reference theory

Let T be `unlimitedReferenceTheory`. It consists of the preserved expanded
theory and the universal closures of the fixed-container comprehension and
represented Choice instances. The proof system is the repository's
`Logic.Derives`. The model construction below uses ordinary set theory.
The executable Lean result proves syntactic consistency in Lean. A formal
ZFC derivation and arithmetized proof transformation remain open.

## Set-sized construction

1. **First membership.** Use a countably infinite label set with one
   universal label and designated numeral labels. Assign initial numeral
   segments to the numeral labels, the full domain to the universal
   label, and the remaining finite subsets bijectively to the remaining
   labels. The finite-segment calculation identifies natural objects and
   successor with the standard natural numbers and their successor.
   The initial arithmetic tables are sets. See `FiniteUniversalSeed`
   and `exists_standard_seed_with_firstPA`.

2. **Ground reservoirs.** Construct the ground chain and its auxiliary
   relational structure of stage indices, labels, incidences, reservoirs
   and assignments. At each stage, the auxiliary reservoir structure
   has the actual power set of its label set as subset sort. Close the
   countable seed under witnesses for formulas and finite parameter
   tuples. Keep the reserved mixed tables and arithmetic seeds in the
   seed. ZFC Choice gives a single-valued subgraph of any relation on
   pair labels in the full subset sort. A guarded first-order formula
   states existence of that subgraph code. Hull elementarity supplies
   a reservoir code for it. The countable matching assigns subsets
   to labels while reserving the prescribed tables. See
   `GroundStageChain`, `GroundReservoirMatching`, `FirstPASeedArrays`
   and `ground_selector_closed`.

3. **Two-level shift.** Fix a nonprincipal ultrafilter U on the natural
   numbers. On assignments from the integers to the natural numbers,
   decide each finite cylinder by iterated U quantification in
   increasing coordinate order. Refining the support past the
   coordinates on which a cylinder depends adds dummy quantifiers.
   Taking a common finite support shows the decisions preserve
   conjunction and complement. They define an ultrafilter on the
   cylinder algebra and extend to an ultrafilter on the assignment
   power set. In the resulting auxiliary ultrapower the finite-support
   representatives form an elementary substructure. For a finite
   parameter tuple, choose a witness as a function of the values of
   that tuple. Its support lies in the union of the parameter supports,
   which proves the Tarski–Vaught witness condition. Translating
   integer coordinates preserves their order and hence all cylinder
   decisions. It induces an automorphism of this substructure.
   Expand by the shift and its inverse and take a countable elementary
   hull containing the integer-indexed stages and named arithmetic
   points. Restrict the shift to obtain the adjacent label sorts and
   the level-two assignment. The selector schema and named
   arithmetic laws transfer through the same diagram. This gives
   the two-level base with represented Choice. See
   `OrderedCylinder`, `FiniteSupportShift`, `NamedStageShift`,
   `frame_choice2` and `two_level_exists_with_choice`.

4. **Successor.** Inject the countable carrier into the natural
   numbers and temporarily interpret the next symbol by the induced
   strict order. In its ultrapower mark the diagonal copy using the
   auxiliary symbol 0. Take a countable elementary hull containing
   the diagonal. The definable minimum schemas transfer from the
   original order. For a definable infinite extension in the
   ultrapower, the coordinate extensions exceed any fixed finite
   bound on a U-large set. At coordinate n choose a point avoiding
   as much of the first n old labels as possible, subject to
   avoiding the finitely many prohibited representatives wherever
   possible. The achievable initial segment lengths are unbounded
   modulo U. The resulting witness avoids every old label and the
   prohibited list modulo U. The formula with the marker transfers
   this freshness assertion into the hull for each finite list.
   Finite protected extensions remain in the diagonal copy by
   elementarity and the finite extension laws. Enumerate the
   definable subsets of the hull in the temporary language, with
   finite parameters. Substitution proves closure under formulas
   reading named fixed predicates, and definable least witnesses
   provide selector closure. Protect the required labels, match
   the remaining countable labels and reservoir extensions, and
   overwrite only the new membership symbol. See
   `OrderedEnlargement`, `DefinableReservoir`, `Reservoir`,
   `OrderedAdvance` and `advance_strengthened`.

5. **One model.** Recode the finite-stage structures by relations on
   subsets of the natural numbers, with the named witnesses carried
   along. These codes lie in a set, so choose a sequence of
   finite-depth structures from that set. Take their ultraproduct over
   a nonprincipal ultrafilter on the natural numbers. Each finite
   axiom instance holds throughout a tail. Łoś's theorem transfers it,
   with the arithmetic names interpreted by their sequences in the
   same ultraproduct. Finite parameter abstraction and universal
   closure identify the two new schemas with T's added sentences.
   See `strengthened_limit`, `strength_schema_fidelity` and
   `unlimited_reference_model`.

## Relative consistency conclusion

The syntax, instance witnesses, finite proofs and satisfaction
recursions are set-coded, and the model construction uses only
set-sized choices and ordinary first-order model theory. The above
is the mathematical argument in ZFC for existence of a model of T.
Soundness follows by induction on a finite derivation tree. Thus the
ordinary metamathematical conclusion is Con(ZFC) ⇒ Con(T): if a
contradiction proof from T existed, its finite code and axiom-instance
witnesses could be checked in ZFC, contradicting its model-existence
and soundness argument.

Lean verifies `unlimited_reference_consistent`, whose exact conclusion
is `¬ Logic.Derives unlimitedReferenceTheory Empty [] (⊥ : L.Formula Empty)`.
The repository still needs an encoded ZFC proof calculus, a formal
translation of the construction into it, and the corresponding
arithmetized proof-checking result to kernel-check the ZFC implication.
The candidate Comparator shares this boundary.
