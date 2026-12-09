import MLEST.HUInfinity.Operations
import MLEST.HUInfinity.PresheafHUBridge

/-!
# Represented internal sites and the sheafification target

Verification scope is recorded in `HU_SHEAFIFICATION_STATUS.md`. This file
introduces definitions and elementary closure lemmas, not an axiom
asserting sheafification or a proof of the final existence target.

Every sieve, matching family, topology, presheaf, and natural map below is
an actual label or a finite tuple of labels in the original carrier.
There is no quantification over arbitrary external families of sections.

The varying sieve and matching-family containers are deliberately read
with membership one. Their typing gives hereditary uniformity, so their
first and second extensions agree. Fixed site and presheaf fields are read
with membership two. Thus the bounded constructions can use the existing
fixed-container comprehension scheme without changing its syntax.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- The two exact graph labels of a represented presheaf. -/
structure PresheafCode (A : Type) where
  fibers : A
  action : A

/-- The ordinary existing relational readout of the two labels. -/
def PresheafCode.read (m : Membership A) (F : PresheafCode A) : PData A :=
  readP m 2 F.fibers F.action

/-- An internal HU presheaf has actual HU total-fiber and action codes.
The exactness clauses exclude irrelevant non-tuple members of the codes. -/
structure PresheafOn (m : Membership A) (C : CatFields A)
    (F : PresheafCode A) : Prop where
  fibers_hu : HU m F.fibers
  action_hu : HU m F.action
  fibers_exact : ExactBin m 2 F.fibers (F.read m).fib
  action_exact : ExactTer m 2 F.action (F.read m).act
  law : PshLaw m C (F.read m)

/-- A represented sieve on c. Its members are arrow labels with codomain c,
and membership is closed under precomposition by every represented arrow. -/
structure SieveOn (m : Membership A) (C : CatFields A)
    (c s : A) : Prop where
  typed : ∀ u, m 1 u s → m 2 u C.arrows ∧ ∃ d, Hom m C d c u
  downward : ∀ d e u v w, Hom m C d c u → Hom m C e d v →
    Co m C u v w → m 1 u s → m 1 w s

/-- The topology is the grade-two graph of pairs (object, sieve label). -/
def Covers (m : Membership A) (J c s : A) : Prop := Graph2 m J c s

/-- Exact first-extension description of the maximal sieve. -/
def MaximalSieve (m : Membership A) (C : CatFields A) (c s : A) : Prop :=
  ∀ u, m 1 u s ↔ m 2 u C.arrows ∧ Graph2 m C.target u c

/-- Exact inverse image of a sieve along an arrow. The composition order
is u after v, consistently with the original Co predicate. -/
def PullbackSieve (m : Membership A) (C : CatFields A) (u s t : A) : Prop :=
  ∀ v, m 1 v t ↔ ∃ a b c w,
    Hom m C a b v ∧ Hom m C b c u ∧ Co m C u v w ∧ m 1 w s

/-- The usual maximality, pullback, and local-character axioms, with every
covering sieve and every inverse image represented by an actual label. -/
structure TopologyOn (m : Membership A) (C : CatFields A) (J : A) : Prop where
  typed : ∀ p, m 2 p J → ∃ c s,
    Pair1 m c s p ∧ Ob m C c ∧ SieveOn m C c s
  maximal : ∀ c, Ob m C c → ∃ s, MaximalSieve m C c s ∧ Covers m J c s
  pullback : ∀ c d u s, Hom m C c d u → Covers m J d s →
    ∃ t, PullbackSieve m C u s t ∧ Covers m J c t
  local_character : ∀ c s t, Covers m J c s → SieveOn m C c t →
    (∀ d u, Hom m C d c u → m 1 u s →
      ∃ v, PullbackSieve m C u t v ∧ Covers m J d v) → Covers m J c t

/-- A matching family is an exact graph of pairs (arrow, value), with its
value at u in the presheaf fiber over the domain of u. In particular q is
a represented family; an arbitrary Lean function is not an input here. -/
structure Matching (m : Membership A) (C : CatFields A)
    (F : PresheafCode A) (c s q : A) : Prop where
  sieve : SieveOn m C c s
  typed : ∀ p, m 1 p q → ∃ u x,
    Pair1 m u x p ∧ m 1 u s ∧ ∃ d, Hom m C d c u ∧ (F.read m).fib d x
  total : ∀ u, m 1 u s → ∃! x, FirstGraph2 m q u x
  compatible : ∀ d e u v w x y,
    Hom m C d c u → Hom m C e d v → Co m C u v w →
    m 1 u s → FirstGraph2 m q u x → (F.read m).act v x y →
    FirstGraph2 m q w y

/-- A section whose restrictions are exactly the values of the supplied
represented matching family. The matching-family typing supplies its
domain and functionality. -/
def Amalgamates (m : Membership A) (C : CatFields A)
    (F : PresheafCode A) (c s q x : A) : Prop :=
  (F.read m).fib c x ∧ ∀ u y,
    m 1 u s → FirstGraph2 m q u y → (F.read m).act u x y

def IsSeparated (m : Membership A) (C : CatFields A) (J : A)
    (F : PresheafCode A) : Prop :=
  ∀ c s q, Covers m J c s → Matching m C F c s q →
    ∀ x y, Amalgamates m C F c s q x →
      Amalgamates m C F c s q y → x = y

/-- The ordinary sheaf condition inside HU, for every represented cover
and every represented compatible family on that cover. -/
def IsSheaf (m : Membership A) (C : CatFields A) (J : A)
    (F : PresheafCode A) : Prop :=
  ∀ c s q, Covers m J c s → Matching m C F c s q →
    ∃! x, Amalgamates m C F c s q x

/-- An exact represented natural transformation, as one HU graph label. -/
structure NaturalCode (m : Membership A) (C : CatFields A)
    (F G : PresheafCode A) (n : A) : Prop where
  hu : HU m n
  exact : ExactTer m 2 n (Ter m 2 n)
  law : NatLaw m C (F.read m) (G.read m) (Ter m 2 n)

/-- Equality of the actual represented composite with a given graph.
The order is n followed by k. -/
def CompositeCode (m : Membership A) (n k t : A) : Prop :=
  ∀ c x y, Ter m 2 t c x y ↔ ∃ z,
    Ter m 2 n c x z ∧ Ter m 2 k c z y

/-- The full represented universal property. The target G ranges over
all pairs of HU graph labels satisfying the presheaf and sheaf laws;
neither a chosen external family nor a pre-existing reflector is assumed. -/
structure SheafificationAt (m : Membership A) (C : CatFields A) (J : A)
    (F S : PresheafCode A) (eta : A) : Prop where
  presheaf : PresheafOn m C S
  sheaf : IsSheaf m C J S
  unit : NaturalCode m C F S eta
  universal : ∀ (G : PresheafCode A), PresheafOn m C G → IsSheaf m C J G →
    ∀ a, NaturalCode m C F G a →
      ∃! b, NaturalCode m C S G b ∧ CompositeCode m eta b a

/-- The existence goal for internal HU sheafification. This definition is
not a newly postulated axiom and is not assumed by a construction theorem. -/
def HasSheafification (m : Membership A) : Prop :=
  ∀ (C : CatFields A), CatLaws m C → HU m C.objects → HU m C.arrows →
    ∀ J, TopologyOn m C J → ∀ F, PresheafOn m C F →
      ∃ (S : PresheafCode A) (eta : A), SheafificationAt m C J F S eta

/-- A covering-code readout retains the exact object and sieve typing. -/
theorem cover_typed {C : CatFields A} {J c s : A}
    (hJ : TopologyOn m C J) (h : Covers m J c s) :
    Ob m C c ∧ SieveOn m C c s := by
  obtain ⟨p, hp, hm⟩ := h
  obtain ⟨c', s', hp', hc, hs⟩ := hJ.typed p hm
  obtain ⟨rfl, rfl⟩ := pair_coordinates hp hp'
  exact ⟨hc, hs⟩

/-- Every represented sieve on an HU arrow object is automatically HU. -/
theorem sieve_hu (comp : CompAt m 2) (uc : UCAt m 2) (ext : Ext m 1)
    {C : CatFields A} {c s : A} (hC : HU m C.arrows)
    (hs : SieveOn m C c s) : HU m s := by
  apply hu_first_collection comp uc ext
  intro u hu
  exact hu_member2 hC (hs.typed u hu).1

/-- The grade-two topology code is itself HU; no separate topology-size
assumption is needed beyond an internal HU site. -/
theorem topology_hu (comp : CompAt m 2) (uc : UCAt m 2) (ext : Ext m 1)
    {C : CatFields A} {J : A} (hC0 : HU m C.objects)
    (hC1 : HU m C.arrows) (hJ : TopologyOn m C J) : HU m J := by
  apply hu_collection comp uc
  intro p hp
  obtain ⟨c, s, hpair, hc, hs⟩ := hJ.typed p hp
  exact hu_pair comp uc ext (hu_member2 hC0 hc)
    (sieve_hu comp uc ext hC1 hs) hpair

/-- Matching-family HU closure, using the existing pointwise fiber
interface. Its represented total-space bound is constructed separately. -/
theorem matching_hu (comp : CompAt m 2) (uc : UCAt m 2) (ext : Ext m 1)
    {C : CatFields A} {F : PresheafCode A} {c s q : A}
    (hC1 : HU m C.arrows) (HF : PshLaw m C (F.read m))
    (hF : HUFibers m C (F.read m)) (hq : Matching m C F c s q) : HU m q := by
  apply hu_first_collection comp uc ext
  intro p hp
  obtain ⟨u, x, hpair, hu, d, _, hx⟩ := hq.typed p hp
  exact hu_pair comp uc ext (hu_member2 hC1 (hq.sieve.typed u hu).1)
    (hu_fiber_member HF hF hx) hpair

/-- These first-read definitions describe the same graph as grade-two
membership once the matching family has been proved HU. -/
theorem matching_read_agrees {q : A} (hq : HU m q) (u x : A) :
    FirstGraph2 m q u x ↔ Graph2 m q u x :=
  graph_first_iff hq u x

theorem sheaf_isSeparated {C : CatFields A} {J : A} {F : PresheafCode A}
    (hF : IsSheaf m C J F) : IsSeparated m C J F := by
  intro c s q hc hq x y hx hy
  obtain ⟨z, _, unique⟩ := hF c s q hc hq
  exact (unique x hx).trans (unique y hy).symm

end MLEST.HUInfinity.Sheafification
