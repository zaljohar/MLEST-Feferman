# Independent audit of the large Erdős–Rado construction

## Result and exact remaining premise

The final canonical Lean declarations are:

```lean
hu_two_level_from_ER
  (H : ER.ERPartitionTheorem) : HUTwoLevelExists

hu_feferman_from_ER
  (H : ER.ERPartitionTheorem) : HUFefermanModelExists
```

The sole explicit hypothesis is the partition statement. It is defined by:

```lean
def ER.partitionCardinal : Cardinal :=
  Order.succ (Cardinal.beth Ordinal.omega0)
abbrev ER.PartitionIndex := ER.partitionCardinal.ord.ToType
def ER.ERPartitionTheorem : Prop := ER.SingleER ER.PartitionIndex
```

`SingleER I` says that every coloring of finite increasing tuples from `I` by natural numbers has a homogeneous increasing sequence of any prescribed finite length. It does not mention MLEST, a reservoir, a shift, an arithmetic model, HU, or the desired endpoint. The usual finite-arity Erdős–Rado theorem with countably many colors supplies this mathematical premise at the displayed cardinal. No proof of that partition theorem has been added to the Lean development, and it has not been installed as an axiom. Thus the displayed Lean theorems are conditional implications, not premise-free model-existence theorems.

The more general final theorem has precisely the cardinal, its uncountability proof, and the corresponding partition relation as arguments:

```lean
hu_feferman_of_singleER (δ : Cardinal) (hδ : Cardinal.aleph0 < δ)
  (H : ER.SingleER δ.ord.ToType) : HUFefermanModelExists
```

The canonical bound file proves uncountability without an additional hypothesis.

## What has actually been discharged

The final proof constructs a concrete bounded-rank first-membership structure, takes the height to be the initial ordinal of `(2^δ)^+`, chooses the actual recursion graph, and preserves its three labels in every stage. Neither the ambient rank structure nor its ability to represent small subsets is a remaining hypothesis.

The following interfaces contain construction properties as fields, but their instances in the final theorem are supplied by existence proofs:

- `ClosedStage`: an actual elementary substructure, cardinality, small-subset representation, completeness of small extensions, and sampling of larger extensions.
- `LargeLink`: literal inclusion and the requisite supply of fresh labels and witnesses. The witnesses are chosen from actual ambient definable sets. Elementarity and ambient representation prove that an unrepresented stage definition has more than the stage cardinality many ambient realizations.
- `Reservoir`: an actual elementary hull of the two-sorted full-subset structure, all definable subsets, and enough nondefinable subsets for the reserved matching.
- `LargeArrayData`: the coherent stage chain, all pairwise assignments, and their exact mixed tables.

The reservoir recursion is not circular: for a row, the incoming assignments are constructed from prior reservoirs, their frozen mixed-table subsets are computed, and those subsets are included in the seed for the new upper reservoir. The record field asserting that the tables belong to that reservoir is then proved.

The final `ReadoutLaws`, `TheoryLaws`, and `ArithmeticLaws` records are proved for this concrete array. They consist of actual ground auxiliary formulas. Their use in intermediate readout lemmas does not leave those formula records as assumptions of the final endpoint.

## Readout and parameter integrity

The shifted frame uses the two adjacent stages of one auxiliary diagram. Its first relation, second relation, assignment map, composition table, arithmetic, and HU witnesses all refer to that same frame.

The named arithmetic compiler uses the established even/odd variable abstraction: ordinary source variables become even variable slots and named parameters become odd slots, so inner binders cannot capture the designated stage or arithmetic names. `stageNamed_correct` proves the exact intended semantics. The universal closure transfers each full arithmetic schema instance with arbitrary shifted number and set parameters.

The arithmetic operations are extracted from the transferred unique-output graph laws. They are not additional supplied functions satisfying arithmetic. The resulting lower reading proves the base axioms and full comprehension/induction schemas; the existing graph transport then yields `HasZ2` on the same frame. The independently transferred first-language laws yield `HasFirstPA` on it.

The NNO construction is stronger than an appeal to PA: the rank seed contains actual countable recursion graphs for represented endomorphisms. The exact finite first-language recursion sentence is transferred, and the externally countable ground number fiber yields pointwise shift-fixedness. This supplies hereditary uniformity and the full graph-coded HU recursion property.

No argument identifies the shifted number object with the external standard natural numbers. Fixedness under the shift does not imply that a finite-support ultrapower class is constant. The internal arithmetic and NNO claims do not need such an identification.

## Scope of the existing endpoint

`HUTwoLevelExists` asks for a nonempty countable carrier carrying the unchanged `TwoLevelTheory`, second-level Choice, and `HasHUNNO`.

`HUFefermanModelExists` asks for a nonempty carrier carrying the unchanged `HUFefermanCandidate`. That candidate combines the prior unlimited categorical candidate, MRPPT, and `HUSetStructure`.

`HUSetStructure` is the existing explicit graph-coded interface: HU points, products, powers, function collections, evaluation, currying, equalizers, sections, and the NNO recursion property. This audit does not claim that the repository separately constructs a Mathlib category of HU objects and proves a categorical ETCS certificate for it. The graph interface is the exact formally checked endpoint.

The `Z2` conclusion uses the repository's internal represented-set/reservoir semantics and its full formula schemas. It does not assert that a countable extracted model contains every external subset of its number domain.

These theorems are not, by themselves, a separate formal syntactic theorem `Con(ZFC) → Con(NF)` or a formalized interpretation of NF. Their exact conclusions are the named MLEST/HU predicates above.

## Independent verification

`AuditERIntegrity.lean`, importing the final `ERFinal.lean`, was checked with the pinned Lean 4.36.0 toolchain using `--trust=0`; the process exited with code 0. The audit prints the exact final theorem types, the definition of the partition hypothesis, and the axiom dependencies of the main construction steps and final endpoints.

All ten audited declarations depend only on:

```text
propext, Classical.choice, Quot.sound
```

In particular there is no `sorryAx` or new custom axiom in the audited dependencies. The result is also consistent with the separate arithmetic audit, which checked nine named compiler/extraction/arithmetic declarations with the same standard axiom set.

Axiom inspection does not discharge explicit hypotheses. The remaining `ERPartitionTheorem` argument is visible in the theorem type even though it does not appear as an axiom dependency.

Relevant raw logs are `er_integrity_audit.log`, `er_arithmetic_axioms.log`, and `er_bound_build.log` in the session scratch root. The parent task additionally performs the integrated project build and frozen-source comparison.
