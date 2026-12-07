# MLEST with HU Infinity: the checked Erdős–Rado construction

## Result

The previously outstanding **large ground-array construction and exact composition-table readout have been implemented and checked in Lean**. The construction now reaches the existing common-model endpoint, including the hereditary-uniform natural number object.

The final declarations in `MLEST/HUInfinity/ERFinal.lean` are:

```lean
theorem hu_two_level_from_ER
    (H : ER.ERPartitionTheorem) : HUTwoLevelExists

theorem hu_feferman_from_ER
    (H : ER.ERPartitionTheorem) : HUFefermanModelExists
```

These are checked implications from **one explicit classical partition premise**. There is no remaining hypothesis asserting the existence of a ground array, an elementary chain, a reservoir, a matching, a shift, an arithmetic model, an NNO on the final carrier, or the requested MLEST model.

The partition theorem itself has not been proved in this Lean project. It remains an ordinary proposition passed as an argument, rather than a newly declared axiom. This distinction matters: a clean axiom audit of an implication does not discharge its explicit hypothesis.

## The precise partition premise

`ERBound.lean` defines

\[
\delta=(\beth_\omega)^+,
\qquad I=\operatorname{ord}(\delta),
\]

and proves \(\aleph_0<\delta\). Its proposition `ERPartitionTheorem` is `SingleER I` for this ordered index type.

In full, `SingleER I` requires that, for every finite arity \(r\), every coloring

\[
c:I^r\longrightarrow\mathbb N,
\]

and every finite target length \(N\), there is a strictly increasing map \(a:N\to I\) such that the color of every increasing \(r\)-tuple selected from this sequence is the same. Values of the coloring on tuples that are not increasing are irrelevant to homogeneity.

The usual finite-arity Erdős–Rado bound, in modern notation,

\[
(\beth_{r-1}(\aleph_0))^+
   \longrightarrow (\aleph_1)^r_{\aleph_0}
\quad(r\ge1),
\]

supplies this finite-target property at the displayed \(\delta\). Arity zero is immediate. A primary reference is P. Erdős and R. Rado, *A Partition Calculus in Set Theory*, Bulletin of the American Mathematical Society 62 (1956), 427–489, especially Theorem 39 and its corollary on printed page 470: <https://www.renyi.hu/~p_erdos/1956-02.pdf>.

The formal construction uses this finite-target property. It does not ask for one infinite homogeneous set simultaneously homogeneous for all arities or all colorings. `finiteER_of_singleER` proves the needed simultaneous finite-family version by combining countably many color values into one natural-number color and padding shorter tuples.

The more general checked theorem permits any uncountable cardinal with the stated property:

```lean
theorem hu_feferman_of_singleER
    (δ : Cardinal) (hδ : Cardinal.aleph0 < δ)
    (H : ER.SingleER δ.ord.ToType) :
    HUFefermanModelExists
```

## 1. A concrete ambient first-membership structure

Set

\[
\kappa=2^\delta,
\qquad \beta=\operatorname{ord}(\kappa^+).
\]

The ambient carrier is a small copy of \(V_\beta\), implemented using Mathlib's `ZFSet` development. The choice of height gives cofinality greater than \(\kappa\), and the height is closed under the finite rank increases used below.

Write \(a_n=\omega+n\). Define an injective relabelling \(b\) that sends \(a_n\) to \(a_{n+1}\) and fixes every set outside this chain. Its range omits exactly \(a_0=\omega\). Define the new first-membership relation by

\[
E(x,a)\iff a=\omega\ \lor\
          \exists t\,[b(t)=a\land x\in t].
\]

Thus the label \(\omega\) is universal, while \(b(t)\) represents the ordinary members of \(t\). In particular, the label \(\omega+1\) represents the ordinary natural numbers. Finite ordinal labels are unchanged.

`LargeSeed.lean` proves the following for this actual relation:

- Extensionality and existence of the universal object.
- Representation of every ambient subset of cardinality at most \(\kappa\).
- First finite sets and first powersets.
- An injective standard numeral sequence with exactly the expected finite membership extensions.
- Every first-natural object of the ground structure is one of these numerals.
- First induction and the full first arithmetic interface used by `TwoLevelTheory`.

Representation of a small subset uses the ordinary set of its members and the relabelling \(b\). The cofinality bound ensures that this ordinary set still belongs to \(V_\beta\). The powerset proof handles ordinary represented sets through their ordinary powersets; the universal case has its own direct witness.

The ground recursion theorem is separate from PA. `LargeSeedRecursion.lean` constructs countable sequence graphs, then proves an actual first-membership NNO with existence and uniqueness of recursion maps. The successor graph is chosen before the elementary stage chain is constructed.

## 2. Elementary stages with the required small-subset closure

The stages must be large enough for the matching construction, yet closed enough for the small-set argument. The cardinal identity

\[
\kappa^\delta=(2^\delta)^\delta=2^\delta=\kappa
\]

provides the closure bound.

`LargeClosure.lean` uses the W-type term algebra for an operation family with at most \(\kappa\) symbols, each of arity at most \(\delta\). The set of terms has cardinality at most \(\kappa\); its evaluated image is an actual closed subset. This proves the closure theorem instead of assuming an inaccessible cardinal or a pre-existing closed universe.

`LargeElementaryClosure.lean` adds the actual Skolem operations needed for first-order elementarity. `LargeStage.lean` includes operations for small-subset representatives and samplers of membership extensions. The resulting `ClosedStage` has cardinality exactly \(\kappa\) and is an elementary substructure of the ambient first-membership model.

The sampling clauses are crucial. If an ambient extension has size less than \(\delta\), the stage contains its entire extension. If it is larger, its trace in the stage has at least \(\delta\) elements. Consequently, a trace of size less than \(\delta\) cannot be a misleading small fragment of a large ambient extension. Such a trace is the complete ambient extension and remains unchanged in later stages.

This is the stability needed later for uniform collection. The relation called “small” in the new auxiliary structure means **cardinality less than \(\delta\)**, not external finiteness.

## 3. Fresh witnesses and the entire stage chain

Suppose a first-language formula with parameters in a stage has no first representative in that stage. Elementarity implies that it has no representative in the ambient structure either. Since every ambient subset of size at most \(\kappa\) is represented, the ambient class defined by the formula must have cardinality greater than \(\kappa\).

Removing the old stage still leaves enough fresh witnesses. There are at most \(\kappa\) formulas with finite parameter lists from a stage of size \(\kappa\). One can therefore choose a set of at most \(\kappa\) witnesses that supplies \(\kappa\) fresh realizations for every relevant unrepresented definition, together with \(\kappa\) fresh labels.

`LargeStageChain.lean` constructs the full well-ordered chain. At each index it closes a common seed together with all preceding link seeds. Since there are at most \(\kappa\) indices, the cardinal bound remains \(\kappa\). Every earlier/later pair obtains an actual elementary inclusion and the required fresh witnesses.

The common seed in the final theorem contains the number-object label, the zero label, and the first-successor graph label. Their first-language recursion law therefore transfers to every stage.

## 4. Reservoirs and protected assignments

For each stage \(S\), consider the full two-sorted structure whose first sort is \(S\) and whose second sort is its external powerset. The language records first membership, the label sort, and subset incidence.

`LargeReservoir.lean` proves cardinal bounds on formulas and definable subsets. Cantor's theorem supplies \(\kappa\) distinct subsets outside the first-language definable family. An actual elementary hull retains all labels, all definable subsets, these fresh subsets, and any prescribed family of at most \(\kappa\) extra subsets. The selected subset sort is the stage reservoir.

The reservoir need not contain the full external powerset. Elementarity is what proves the required query-separation and selector laws inside the chosen reservoir. `LargeReservoirClosure.lean` proves these laws directly.

`LargeMatching.lean` constructs injective selections by well-ordered recursion and combines selections in both directions through relational Schröder–Bernstein. `LargeGroundRows.lean` applies this to the fresh labels and fresh subsets. Old first extensions are reserved, and definable sets receive labels satisfying all their defining conditions. The fresh-witness supply and elementarity prove these protection conditions.

## 5. Exact composition tables without a circular reservation

At an upper stage, the construction proceeds in this order:

1. Use the already constructed lower reservoirs to choose every incoming assignment.
2. Compute each actual mixed composition-table subset from that assignment and the two stage memberships.
3. Put these computed subsets into the seed used to construct the upper reservoir.

A table is therefore computed before the reservoir that must contain it is chosen. No reservoir is assumed in advance to contain a table depending on that same reservoir.

`LargeArrayConstruction.exists_rank_array` constructs the complete `LargeArrayData` record, including all incoming assignments and every required exact table. The generic record is only an intermediate interface; its existence is proved from the concrete rank structure and ordinary cardinal parameters.

The formula transferred and read back is the existing mixed-table formula from the frozen project. `ERReadout.frame_hasCompositionTable` proves the original `HasCompositionTable` predicate on the extracted shift frame. It does not replace the table by a weaker surrogate.

## 6. The auxiliary diagram and the shift

`LargeAuxiliary.lean` presents the constructed array using explicit tagged nodes:

- Ordered stage indices.
- Literal labels from the common ambient carrier.
- Literal ambient subsets serving as reservoir codes.
- Finite tuples for assignments, tables, and enumeration.

Relation 9 marks codes of size less than \(\delta\). Every unmarked code has an injective enumeration indexed by \(I\). All structural, reserved-assignment, small-representation, stability, enumeration, and table laws are proved for this presentation.

The checked ER modules construct the finite-pattern ultrafilter, the elementary finite-support hull, and its translation automorphism from `SingleER`. A countable elementary reduction preserves the integer-indexed stages, the chosen names, and the shift. This produces the countable auxiliary diagram used by the readout.

The countable-fiber theorem proves pointwise shift-fixedness for a transferred fiber whose ground extension is externally countable. It does **not** identify each element of that transferred fiber with a constant ultrapower class. In particular, the final number object need not be externally standard.

For uniform collection, an auxiliary code whose members are all fixed must be marked small: otherwise its injective enumeration, together with the moving stage indices, contradicts injectivity. A small code has a first representative whose extension is stable across the adjacent stages. This gives the exact fixed-subset representation required by the existing shift certification.

## 7. Arithmetic and HU's natural number object on the same frame

All standard numeral labels lie in every stage, by finite closure and extensionality. The successor, addition, and multiplication graph sets are countable, so small-subset closure gives actual first representatives and reservoir codes for them. Elementary preservation of the pair and triple predicates proves that the corresponding lifted subsets are literally the same across stages.

`LargeArithmeticSeeds.lean` therefore supplies coherent arithmetic names. `LargeArithmeticReading.lean` proves an exact interpretation: number quantifiers range over the numeral labels, while set quantifiers range over the actual reservoir subsets of that number domain. Full impredicative comprehension is obtained by reflecting its first-order encoding through the elementary reservoir hull.

`ERArithmeticReadout.lean` transfers the actual named graph laws and every arithmetic schema instance. It extracts operations from the unique-output graph laws and proves the repository's internal `HasZ2`. The independently transferred first-language PA sentences give `HasFirstPA`. Neither final arithmetic interface is assumed.

The NNO uses three separate label names, in slots 10–12, alongside the arithmetic reservoir-code names in slots 1–5. `FirstNNOSyntax.lean` reifies the exact first-language recursion property and transitivity. `LargeNamedNNO.lean` proves the resulting named law in the constructed array. `ERNamedNNO.lean` transfers it into the shift frame.

The number label is fixed. Every member of its countable ground fiber is also fixed by the shift. Transitivity and the checked hereditary-uniform operations then prove that the number object belongs to HU. The first recursion theorem yields the full graph-coded NNO universal property there.

This is more than establishing arithmetic induction: it proves existence and uniqueness of the represented recursion map for the relevant endomorphism data.

## 8. The unchanged endpoint

`HUTwoLevelExists` asks for one nonempty countable carrier with:

- The unchanged `TwoLevelTheory`, including the exact composition table, first arithmetic, and internal second-order arithmetic.
- Choice at level two.
- `HasHUNNO`.

`EREndpointAssembly.lean` assembles all these facts on the same extracted frame. `ERFinal.lean` then applies the existing all-level extension theorem, preserving the additional NNO law on the same final carrier. The result is `HUFefermanModelExists`, whose candidate contains the prior unlimited categorical endpoint, MRPPT, and `HUSetStructure`.

The latter is the existing graph-coded interface for HU points, products, powers, function objects, evaluation, currying, equalizers, sections, and the NNO. The package does not add a separate Mathlib `Category` construction with a bundled categorical ETCS certificate. That categorical identification should be distinguished from the checked graph interface.

Likewise, internal `Z2` is the repository's full formula-schema theory with represented-set semantics. It is not a claim that the countable model contains every external subset of its number domain.

## Status and foundational scope

| Obligation | Current status |
|---|---|
| Concrete large rank seed and first recursion | Proved and compiled |
| Closed elementary stages and fresh witnesses | Proved and compiled |
| Entire large ground array and protected assignments | Proved and compiled |
| Exact mixed-table reservation and final readout | Proved and compiled |
| Full ground theory and arithmetic laws | Proved and compiled |
| HU NNO on the same extracted frame | Proved and compiled |
| Existing all-level common-model endpoint | Proved as an implication from `ERPartitionTheorem` |
| Classical Erdős–Rado partition theorem inside Lean | Explicit remaining premise; not implemented |
| A ZC-only derivation | Not established |
| Separate bundled categorical ETCS development | Not established by this package |

The construction is the ordinary ZFC route and uses no measurable or inaccessible cardinal hypothesis. In a conventional mathematical relative-consistency argument, the cited ZFC partition theorem supplies the final input. A completely self-contained Lean theorem without the `H` argument still requires a formal proof of that partition theorem.

The checked endpoint concerns the stated MLEST/HU predicates. It is not, by itself, a separate formal syntactic theorem `Con(ZFC) → Con(NF)` or a formalized interpretation of NF.

## Reproduction

The project pins Lean 4.36.0 and the original mathlib revision in `lake-manifest.json`. From the extracted project root:

```bash
lake exe cache get
lake build MLEST.HUInfinity.ERFinal
lake env lean --trust=0 AuditERFinal.lean
```

Retain the supplied `lake-manifest.json` so that dependency revisions stay pinned. An environment with dependencies already present can start with the build command.

The final audit prints the exact theorem types and all principal axiom dependencies. They are only `propext`, `Classical.choice`, and `Quot.sound`. No `sorryAx` or project-specific axiom occurs in the audited final proofs. The explicit ER hypothesis remains visible in the theorem types.

The accompanying verification report records the integrated build, original-source comparison, and archived logs. Historical checkpoint documents are retained for provenance; this document and `ERFinal.lean` describe the current result.
