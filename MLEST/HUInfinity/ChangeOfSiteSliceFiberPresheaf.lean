import MLEST.HUInfinity.ChangeOfSiteSliceTotalPresheaf

/-!
# Stage 10: represented fiber presheaf of a coded natural map

Given a represented HU site `S`, represented presheaves `H,F`, and a
represented natural transformation `η : H ⟶ F`, we construct the fiber
presheaf on the represented element site `categoryOfElementsSite S F`.

The fiber above a literal object pair `(c,x)` comprises sections `y ∈ H(c)`
whose η-image is x. Restriction is the pre-existing H action. Naturality
of η proves that the restricted value lies over the F-restriction of x.

All representations use actual membership-two graph labels from Stage 8,
not metatheoretic powersets or an extra replacement principle.

IMPORTANT: this source is a proof CANDIDATE. It has not been elaborated or
kernel checked. No `sorry` or additional axioms are introduced.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- The pair `(c,x)` defining a fiber is a genuine object of the
represented element site. -/
theorem slice_fiber_object_typed
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {o y : A} (hy : SliceFiberRel S η o y) :
    Ob m (categoryOfElementsSite S F).cat o := by
  obtain ⟨c, x, hpo, hHy, hη⟩ := hy
  have hFx : (F.code.read m).fib c x :=
    (η.property.law.typed c y x hη).2
  change m 2 o (canonicalElementSiteLabels S F).graph.fields.objects
  exact ((canonicalElementSiteLabels S F).graph.objects_exact o).mpr
    ⟨c, x, hpo, hFx⟩

/-- Naturality of the original coded map is exactly the compatibility
needed to restrict a section inside the appropriate fiber. -/
theorem slice_fiber_action_typed
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {a y y' : A} (hact : SliceFiberActionRel S η a y y') :
    ∃ od oc, Hom m (categoryOfElementsSite S F).cat od oc a ∧
      SliceFiberRel S η oc y ∧ SliceFiberRel S η od y' := by
  obtain ⟨u, x, c, hpa, ht, hη, hHact⟩ := hact
  obtain ⟨d, e, hu, hy, hy'⟩ := H.valid.law.typedAct u y y' hHact
  have he : e = c := graph_functional S.laws.2.1 hu.2 ht
  subst e
  have hx : (F.code.read m).fib c x :=
    (η.property.law.typed c y x hη).2
  obtain ⟨x', hFact, _⟩ := F.valid.law.total d c u x hu hx
  have hx' : (F.code.read m).fib d x' :=
    (act_output S.laws F.valid.law hu hFact).2
  have hη' : Ter m 2 η.val d y' x' :=
    η.property.law.natural d c u y y' x x' hu hHact hη hFact
  obtain ⟨od, hpod⟩ := exists_pair S.theory.1.2.1 d x'
  obtain ⟨oc, hpoc⟩ := exists_pair S.theory.1.2.1 c x
  have hhom : Hom m (categoryOfElementsSite S F).cat od oc a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od oc a
    exact element_hom_of_pair S F (canonicalElementSiteLabels S F).graph
      hpa hpod hpoc hu hx hFact
  exact ⟨od, oc, hhom,
    ⟨c, x, hpoc, hy, hη⟩,
    ⟨d, x', hpod, hy', hη'⟩⟩

/-- For any represented element arrow and source section of its target
fiber, there is an H-restriction over the uniquely determined source tag.
This is the essential nontrivial step of the inverse construction. -/
theorem slice_fiber_action_total_witness
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {od oc a y : A}
    (ha : Hom m (categoryOfElementsSite S F).cat od oc a)
    (hy : SliceFiberRel S η oc y) :
    ∃ y', SliceFiberRel S η od y' ∧
      SliceFiberActionRel S η a y y' := by
  have haE : Hom m (canonicalElementSiteLabels S F).graph.fields od oc a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od oc a at ha
    exact ha
  obtain ⟨d, c, u, x, x', hpa, hpod, hpoc, hu, hFact⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph haE
  obtain ⟨c', x₀, hpoc', hHy, hη⟩ := hy
  obtain ⟨hc, hx⟩ := pair_coordinates hpoc hpoc'
  subst c'
  subst x₀
  obtain ⟨y', hHact, _⟩ := H.valid.law.total d c u y hu hHy
  have hHy' : (H.code.read m).fib d y' :=
    (act_output S.laws H.valid.law hu hHact).2
  have hη' : Ter m 2 η.val d y' x' :=
    η.property.law.natural d c u y y' x x' hu hHact hη hFact
  exact ⟨y', ⟨d, x', hpod, hHy', hη'⟩,
    ⟨u, x, c, hpa, hu.2, hη, hHact⟩⟩

/-- The action along any represented element arrow is total and unique. -/
theorem slice_fiber_action_total
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {od oc a y : A}
    (ha : Hom m (categoryOfElementsSite S F).cat od oc a)
    (hy : SliceFiberRel S η oc y) :
    ∃! y', SliceFiberActionRel S η a y y' := by
  obtain ⟨y', _, hact⟩ := slice_fiber_action_total_witness S η ha hy
  exact ⟨y', hact, fun y'' hact' =>
    slice_fiber_action_functional S η hact' hact⟩

/-- An identity arrow of the category of elements restricts by the
identity arrow of the base category. -/
theorem slice_fiber_action_ident
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {o a y : A} (hi : Id m (categoryOfElementsSite S F).cat o a)
    (hy : SliceFiberRel S η o y) :
    SliceFiberActionRel S η a y y := by
  have hiE : Graph2 m (canonicalElementSiteLabels S F).graph.fields.ident o a := by
    change Graph2 m (canonicalElementSiteLabels S F).graph.fields.ident o a at hi
    exact hi
  obtain ⟨_, _, c, x, i, hpo, hpa, hiBase⟩ :=
    (element_ident_read S F (canonicalElementSiteLabels S F).graph o a).mp hiE
  obtain ⟨c', x', hpo', hyH, hη⟩ := hy
  obtain ⟨hc, hx⟩ := pair_coordinates hpo hpo'
  subst c'
  subst x'
  exact ⟨i, x, c, hpa, (ident_hom S.laws hiBase).2,
    hη, H.valid.law.ident c i y hiBase hyH⟩

/-- Composition of fiberwise restrictions is inherited from H. The
second coordinate of each element arrow is its codomain F-section. -/
theorem slice_fiber_action_comp
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {g f h y₀ y₁ y₂ : A}
    (hcomp : Co m (categoryOfElementsSite S F).cat g f h)
    (hg : SliceFiberActionRel S η g y₀ y₁)
    (hf : SliceFiberActionRel S η f y₁ y₂) :
    SliceFiberActionRel S η h y₀ y₂ := by
  have hcompE : Graph3 m (canonicalElementSiteLabels S F).graph.fields.comp g f h := by
    change Graph3 m (canonicalElementSiteLabels S F).graph.fields.comp g f h at hcomp
    exact hcomp
  obtain ⟨_, _, _, v, x, u, z, w, hpg, hpf, hph, hco, hFact⟩ :=
    (element_comp_read S F (canonicalElementSiteLabels S F).graph g f h).mp hcompE
  obtain ⟨v', x', c, hpg', ht, hη, hHg⟩ := hg
  obtain ⟨u', z', d, hpf', _, _, hHf⟩ := hf
  obtain ⟨hv, hx⟩ := pair_coordinates hpg hpg'
  obtain ⟨hu, hz⟩ := pair_coordinates hpf hpf'
  subst v'
  subst x'
  subst u'
  subst z'
  have hwt : Graph2 m S.cat.target w c :=
    (S.laws.2.2.2.2.2.1 v u w c hco).2.mpr ht
  have hHcomp : (H.code.read m).act w y₀ y₂ :=
    H.valid.law.comp v u w y₀ y₁ y₂ hco hHg hHf
  exact ⟨w, x, c, hph, hwt, hη, hHcomp⟩

/-- The complete represented five-clause presheaf laws for fibers. -/
theorem slice_fiber_presheaf_law
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F) :
    PshLaw m (categoryOfElementsSite S F).cat
      ⟨SliceFiberRel S η, SliceFiberActionRel S η⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro o y hy
    exact slice_fiber_object_typed S η hy
  · intro a y y' ha
    exact slice_fiber_action_typed S η ha
  · intro od oc a y ha hy
    exact slice_fiber_action_total S η ha hy
  · intro o a y hi hy
    exact slice_fiber_action_ident S η hi hy
  · intro g f h y₀ y₁ y₂ hcomp hg hf
    exact slice_fiber_action_comp S η hcomp hg hf

/-- Exact semantic data of the proposed fiber presheaf. -/
def SliceFiberPData (S : HUSite m) {F H : HUPresheaf S}
    (η : H ⟶ F) : PData A where
  fib := SliceFiberRel S η
  act := SliceFiberActionRel S η

/-- The Stage 8 bounded-comprehension certificates represent the fiber
object and action graphs at literal grade two. -/
theorem slice_fiber_grade_two_rep
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F) :
    PRep m 2 (SliceFiberPData S η) := by
  obtain ⟨p, _, hp⟩ := slice_fiber_object_label S η
  obtain ⟨q, _, hq⟩ := slice_fiber_action_label S η
  exact ⟨p, q, hp, hq⟩

/-- Each actual fiber-section is HU because it is an H-section. -/
theorem slice_fiber_value_hu
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {o y : A} (hy : SliceFiberRel S η o y) : HU m y := by
  obtain ⟨c, x, hpo, hHy, hη⟩ := hy
  exact presheaf_value_hu H.valid hHy

/-- Existence of an actual HU-coded presheaf on the represented element
site with precisely the expected graph readout. -/
theorem slice_fiber_presheaf_exists
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F) :
    ∃ K : HUPresheaf (categoryOfElementsSite S F),
      K.code.read m = SliceFiberPData S η := by
  apply hu_presheaf_of_rep (categoryOfElementsSite S F)
  · exact slice_fiber_presheaf_law S η
  · intro o y hy
    exact slice_fiber_value_hu S η hy
  · exact slice_fiber_grade_two_rep S η

/-- Choice from proved existence, not an additional comprehension axiom. -/
noncomputable def sliceFiberPresheaf
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F) :
    HUPresheaf (categoryOfElementsSite S F) :=
  Classical.choose (slice_fiber_presheaf_exists S η)

/-- Exact readout of the constructed coded fiber presheaf. -/
theorem sliceFiberPresheaf_read
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F) :
    (sliceFiberPresheaf S η).code.read m = SliceFiberPData S η :=
  Classical.choose_spec (slice_fiber_presheaf_exists S η)

end MLEST.HUInfinity.ChangeOfSite
