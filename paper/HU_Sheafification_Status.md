# Internal HU sheafification: complete checked integration

**Date:** 9 December 2026.  
**Project:** Proving Con(NF), supplied MLEST–Feferman–HU source.  
**Result:** the represented associated-sheaf theorem, bundled adjunction, finite-limit preservation, and elementary topos of represented HU sheaves are all kernel checked.

The earlier statement that left exactness, a bundled adjunction, and a sheaf-topos instance were missing is superseded by this version.

## 1. Complete endpoint

```lean
import MLEST.HUInfinity.SheafTopos

-- Namespace: MLEST.HUInfinity.Sheafification
theorem hu_sheafification_complete (S : HUSite m) :
  HUSheafificationComplete S
```

The conclusion is the following proved bundle:

```lean
structure HUSheafificationComplete (S : HUSite m) : Prop where
  topos : IsElementaryTopos (HUSheaf S)
  adjunction : Nonempty (sheafificationFunctor S ⊣ sheafInclusion S)
  leftExact : PreservesFiniteLimits (sheafificationFunctor S)
```

`HUSite m` contains the existing `UnlimitedTheory m`, an actual category code with its category laws, HU object and arrow containers, and a represented Grothendieck topology. It does not contain a sheafification, left-exactness assertion, exponential object, or subobject classifier. All those structures are conclusions of the construction.

The original endpoint is retained:

```lean
hu_has_sheafification (U : UnlimitedTheory m) : HasSheafification m
```

It constructs an actual associated-sheaf code and unit graph for each represented HU presheaf. The new endpoint packages that result into categories and functors, proves finite-limit preservation, and constructs the remaining elementary-topos structure.

## 2. The three requested gaps are closed

| Requested component | Checked declaration | Result |
| --- | --- | --- |
| Bundled associated-sheaf functor | `sheafificationFunctor S` | `HUPresheaf S ⥤ HUSheaf S` |
| Bundled adjunction | `sheafificationAdjunction S` | `sheafificationFunctor S ⊣ sheafInclusion S` |
| Reflective inclusion | `sheafInclusion_reflective S` | Fully faithful inclusion with the constructed left adjoint |
| Finite-limit preservation | `sheafification_preservesFiniteLimits S` | `PreservesFiniteLimits (sheafificationFunctor S)` |
| Sheaf finite limits | `huSheaf_hasFiniteLimits S` | `HasFiniteLimits (HUSheaf S)` |
| Sheaf cartesian products | `huSheaf_cartesian S` | `CartesianMonoidalCategory (HUSheaf S)` |
| Sheaf exponentials | `huSheaf_monoidalClosed S` | `MonoidalClosed (HUSheaf S)` for that cartesian structure |
| Complete subobject classifier | `huSheafClassifier S` | Actual Mathlib `Subobject.Classifier (HUSheaf S)` |
| Classifier instance | `huSheaf_hasSubobjectClassifier S` | `HasSubobjectClassifier (HUSheaf S)` |
| Elementary-topos instance | `huSheaf_elementaryTopos S` | `IsElementaryTopos (HUSheaf S)` |
| Combined conclusion | `hu_sheafification_complete S` | Topos, adjunction, and left exactness together |

The pinned Mathlib version supplies component interfaces rather than a single elementary-topos class. The new `IsElementaryTopos` is an explicit propositional bundle of those existing interfaces:

```lean
class IsElementaryTopos (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] : Prop where
  finiteLimits : HasFiniteLimits C
  closed : Nonempty (MonoidalClosed C)
  classifier : HasSubobjectClassifier C
```

Its HU-sheaf instance is filled from the proved component instances. This definition adds no axiom and does not replace any construction by an assumed topos property.

## 3. What the formal proofs establish

### 3.1 Categories and adjunction

`HUPresheaf S` carries the original total fiber/action graph labels and its `PresheafOn` certificate. Every morphism is a literal carrier label satisfying `NaturalCode`. Identity and composition are represented HU graphs; their category laws are equality of exact labels.

`HUSheaf S` is the full subcategory satisfying the represented sheaf condition. The action of sheafification on a map is its unique extension along the constructed unit. The universal property proves the functor laws and natural hom equivalence used by the actual Mathlib `Adjunction`.

### 3.2 Left exactness

The formal construction supplies actual represented terminal, product, and equalizer presheaves, their maps, and their categorical limit proofs. It also constructs plus on morphisms and proves identity, composition, and unit naturality.

Three checked comparison theorems are central:

- `plus_terminal_fiber`: plus preserves singleton terminal fibers.
- `plus_product_fiber`: two plus classes have a unique joint lift from plus of the product, using intersections of covering sieves.
- `plus_equalizer_fiber`: a class whose two images agree has a unique lift from plus of the equalizer, using a covering refinement where the representing values already agree.

The comparisons yield actual represented isomorphisms and limit cones. Mathlib's construction of finite limits from finite products and equalizers gives `huPlus_preservesFiniteLimits`; composition gives the double-plus result.

`huDoublePlusReflectionIso` proves a natural isomorphism between double plus and the chosen associated-sheaf functor followed by inclusion. Preservation transports across this isomorphism. The fully faithful inclusion reflects limits, giving left exactness of the actual bundled left adjoint.

### 3.3 Exponentials

The ambient represented presheaf exponentials are constructed explicitly. At a base object `c`, a value is an actual represented natural-section graph on the representable at `c` times the input presheaf. Varying section graphs are read at membership one; their total fiber and action codes are represented HU objects at membership two.

Evaluation and currying are actual natural-map labels, with proved inverse equations. `huExponentialAdjunction` packages their universal property, and `huPresheaf_monoidalClosed` supplies ambient cartesian closure.

Mathlib's generic reflective-subcategory theorem transfers that structure to sheaves. Its product-preservation hypothesis is discharged by the proved left exactness of this reflector. No ambient cartesian closure or sheaf exponential is assumed.

### 3.4 Subobject classifier

`omegaSheaf S` is the actual represented sheaf of `J`-closed sieves. Restriction is represented pullback. Its sheaf proof constructs the sieve where a matching family is locally maximal and takes its represented closure.

`sheafTruth S` selects the maximal sieve. For a sheaf monomorphism `f : F ⟶ G`, the characteristic sieve of a section `y` contains exactly the arrows along which the restriction of `y` has a preimage under `f`. Constructing and gluing unique represented local lifts proves that this sieve is closed.

The classifier proves both universal-property clauses:

1. `characteristic_isPullback` proves the characteristic square is a categorical pullback. The lifting map is a constructed HU graph.
2. `characteristic_unique_map` proves uniqueness among all candidate characteristic maps. The proof uses finite-limit-preserving fiber evaluation to read an arbitrary categorical pullback, then recovers every arrow of its truth-value sieve by restriction.

Thus `huSheafClassifier` supplies every Mathlib classifier field, including pullback and uniqueness.

## 4. Source map

The overlay now contains **37 Lean modules**: the previous 16 modules, with the audit expanded, and 21 additional modules. All original project files remain unchanged.

| New module in `MLEST/HUInfinity/` | Content |
| --- | --- |
| `SheafCategories.lean` | Actual represented presheaf and sheaf categories |
| `SheafAdjunction.lean` | Functor, hom equivalence, adjunction, reflective inclusion |
| `SheafFiber.lean` | Fiber/map readouts and exact representation bridges |
| `SheafLimitData.lean` | Actual terminal, product, equalizer codes and maps |
| `SheafFiniteLimits.lean` | Categorical limit proofs and finite-limit instances |
| `SheafPointwise.lean` | Represented inverse graphs, fiberwise monomorphisms, terminal sheaf |
| `SheafPlusMaps.lean` | Plus on represented maps and its algebraic laws |
| `SheafPlusLeftExact.lean` | Terminal, product, and equalizer comparisons |
| `SheafPlusFunctor.lean` | Plus functor, double plus, comparison with reflection |
| `SheafPointwiseLimits.lean` | Represented comparison isomorphisms and limit criteria |
| `SheafLeftExact.lean` | Actual `PreservesFiniteLimits` instances |
| `SheafExponentials.lean` | Represented exponentials, evaluation, curry, universal property |
| `SheafCartesianClosed.lean` | Ambient exponential adjunction and closed structure |
| `SheafClosedStructure.lean` | Cartesian closed structure on represented sheaves |
| `SheafClosedSieves.lean` | Represented closure, pullback, and closed-sieve laws |
| `SheafOmega.lean` | Closed-sieve presheaf and its sheaf proof |
| `SheafCharacteristic.lean` | Represented characteristic maps and closedness |
| `SheafPullbackFibers.lean` | Actual represented lifts from fiberwise pullback data |
| `SheafEvaluation.lean` | Finite-limit-preserving fiber evaluation |
| `SheafClassifier.lean` | Complete classifier square, uniqueness, and instance |
| `SheafTopos.lean` | Complete integration endpoint and elementary-topos certificate |

The previous effective-quotient, matching-family, plus, gluing, and universal-property modules remain included. `SheafificationAudit.lean` now imports the complete endpoint and audits its principal components.

## 5. Verification

The checked environment is the exact version specified by the supplied project:

- Lean `4.36.0`, compiler commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Mathlib tag `v4.36.0`, resolved revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The complete endpoint build succeeded with exit code **0**:

```bash
lake build MLEST.HUInfinity.SheafTopos
```

Lake reported `Build completed successfully (3129 jobs).` This records the complete endpoint's dependency closure, rather than every unrelated endpoint of the original repository.

The expanded audit command also succeeded with exit code **0**:

```bash
lake env lean MLEST/HUInfinity/SheafificationAudit.lean
```

The audit prints the site and conclusion interfaces and checks 26 major construction results, including the adjunction, plus comparison theorems, finite-limit preservation, both cartesian closed structures, classifier, and complete endpoint. Every audited result has exactly these logical dependencies:

```text
[propext, Classical.choice, Quot.sound]
```

There is no `sorryAx` or project-specific axiom dependency. The source scan found no axiom declarations, admissions, unsafe declarations, `native_decide`, or explicit proof bypasses. The base comparison confirms that all 964 original regular project files are unchanged and none were deleted. The archive contains the actual combined build log, expanded axiom-audit output, source-audit report, and checksum manifest.

## 6. Foundational scope

The result applies inside the existing HU system. It adds no Replacement scheme, collection principle, or object-level choice axiom. The existing `UnlimitedTheory` already includes represented relational choice `RC`; the Lean packaging uses ordinary metatheoretic `Classical.choice` to select from proved existence results. No simultaneous selection of class representatives or covering refinements is required by the gluing proof.

The intended full HU model already has its NNO. This extension leaves that structure intact. The sheafification and topos construction need no additional NNO premise; the existing model can support both results at once.

All objects and morphisms remain represented internal HU data. Auxiliary external fiber functions are readouts of existing graphs. They do not enlarge the morphism collection. The resulting category is the external category of represented internal HU sheaves; the theorem does not assert one HU container of all its objects or an equivalence with all external `Type`-valued sheaves.

The original model-existence endpoints and their premises are unchanged. This is a completed internal sheafification/topos extension, not a new NF-consistency or model-existence theorem. Replacement remains the separate deferred extension.

## 7. Install and use

The archive is an additive overlay for the supplied MLEST–Feferman–HU project. Copy its `MLEST/` directory into the original project root, retaining the existing toolchain and dependency manifest. Then run the two verification commands above.

Import `MLEST.HUInfinity.SheafTopos` for the complete result. Importing the older `MLEST.HUInfinity.Sheafification` still gives the original represented existence/universal-property endpoint.
