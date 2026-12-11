import MLEST.HUInfinity.ChangeOfSiteSliceReconstruction

/-!
# Change of site — Stage 12: the other represented slice reconstruction

For a represented presheaf G on the category of elements of F, put
  K = Σ_F G,   π : K ⟶ F,   L = Fib(π).

This module constructs an isomorphism G ≅ L on the *represented* element
site. The two relations use the original primitive pair codes
  y ↦ ⟨x,y⟩₁,    ⟨x,y⟩₁ ↦ y
for each object ⟨c,x⟩₁. They are represented by grade-two natural-map
labels, not merely external functions on meta-level fibers.

IMPORTANT: This is an uncompiled proof candidate. Lean elaboration and
kernel verification of Stages 5–12 have not been performed in the current
execution environment. This does not yet construct functors or an
isomorphism of sheaf categories.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- Fibers of the total-family projection, re-expressed as a represented
presheaf on the element site. -/
noncomputable def fiberAfterTotal (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    HUPresheaf (categoryOfElementsSite S F) :=
  sliceFiberPresheaf S (sliceTotalProjection S F G)

/-- Exact relation between original sections y of G(o) and reconstructed
sections z of Fib(Σ_F G → F)(o). Here o is itself the primitive pair
(c,x), while z is the primitive pair (x,y). -/
def SecondTagRel (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (o y z : A) : Prop :=
  ∃ c x, Pair1 m c x o ∧ Pair1 m x y z ∧
    (F.code.read m).fib c x ∧ (G.code.read m).fib o y

def SecondUntagRel (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (o z y : A) : Prop := SecondTagRel S F G o y z

/-- The crucial fiber readout: the fiber of the projection over (c,x)
is *exactly* the tagged fiber G(c,x), with no extraneous sections. -/
theorem fiber_after_total_iff (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (o z : A) :
    ((fiberAfterTotal S F G).code.read m).fib o z ↔
      ∃ y, SecondTagRel S F G o y z := by
  change ((sliceFiberPresheaf S (sliceTotalProjection S F G)).code.read m).fib o z ↔ _
  rw [sliceFiberPresheaf_read S (sliceTotalProjection S F G)]
  change SliceFiberRel S (sliceTotalProjection S F G) o z ↔ _
  constructor
  · rintro ⟨c, x, hpo, hK, hπ⟩
    have hπ' : SliceTotalProjectionRel S F G c z x :=
      (sliceTotalProjection_read S F G c z x).mp hπ
    obtain ⟨_hK', y, hxy⟩ := hπ'
    have hK' : SliceTotalFiberRel S F G c z := by
      change ((sliceTotalPresheaf S F G).code.read m).fib c z at hK
      rw [sliceTotalPresheaf_read S F G] at hK
      exact hK
    obtain ⟨x₀, y₀, o₀, hxy₀, hpo₀, hFx, hGy⟩ := hK'
    have hx : x = x₀ := (pair_coordinates hxy hxy₀).1
    have hy : y = y₀ := (pair_coordinates hxy hxy₀).2
    subst x₀
    subst y₀
    have ho : o = o₀ := pair_code_unique S.theory.1.1.ext1 hpo hpo₀
    subst o₀
    exact ⟨y, c, x, hpo, hxy, hFx, hGy⟩
  · rintro ⟨y, c, x, hpo, hxy, hFx, hGy⟩
    have hz : SliceTotalFiberRel S F G c z :=
      ⟨x, y, o, hxy, hpo, hFx, hGy⟩
    have hK : ((sliceTotalPresheaf S F G).code.read m).fib c z := by
      rw [sliceTotalPresheaf_read S F G]
      exact hz
    have hπ : Ter m 2 (sliceTotalProjection S F G).val c z x :=
      (sliceTotalProjection_read S F G c z x).mpr ⟨hz, y, hxy⟩
    exact ⟨c, x, hpo, hK, hπ⟩

/-- The exact section code and base tag are fixed by the element object. -/
theorem second_tag_unique (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {o y z z' : A} (hz : SecondTagRel S F G o y z)
    (hz' : SecondTagRel S F G o y z') : z = z' := by
  obtain ⟨c, x, ho, hxy, _, _⟩ := hz
  obtain ⟨c', x', ho', hx'y, _, _⟩ := hz'
  have he : x = x' := (pair_coordinates ho ho').2
  subst x'
  exact pair_code_unique S.theory.1.1.ext1 hxy hx'y

/-- An element-site object has a unique pair of base coordinates. -/
theorem second_tag_exists (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {o y : A} (hy : (G.code.read m).fib o y) :
    ∃ z, SecondTagRel S F G o y z := by
  have ho : Ob m (categoryOfElementsSite S F).cat o :=
    G.valid.law.typedFib o y hy
  change m 2 o (canonicalElementSiteLabels S F).graph.fields.objects at ho
  obtain ⟨c, x, hpo, hFx⟩ :=
    ((canonicalElementSiteLabels S F).graph.objects_exact o).mp ho
  obtain ⟨z, hxy⟩ := exists_pair S.theory.1.2.1 x y
  exact ⟨z, ⟨c, x, hpo, hxy, hFx, hy⟩⟩

/-- An action in the reconstructed fiber presheaf transports tagged
G-sections along the same element arrow. This is the key naturality lemma
for both the tag and untag maps. -/
theorem second_tag_restrict (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {od oc a y y' z z' : A}
    (ha : Hom m (categoryOfElementsSite S F).cat od oc a)
    (hG : (G.code.read m).act a y y')
    (hTag : SecondTagRel S F G oc y z)
    (hL : ((fiberAfterTotal S F G).code.read m).act a z z') :
    SecondTagRel S F G od y' z' := by
  have hL' : SliceFiberActionRel S (sliceTotalProjection S F G) a z z' := by
    change ((sliceFiberPresheaf S (sliceTotalProjection S F G)).code.read m).act a z z' at hL
    rw [sliceFiberPresheaf_read S (sliceTotalProjection S F G)] at hL
    exact hL
  obtain ⟨u, x, c, hpa, _ht, hπ, hK⟩ := hL'
  have hπ' : SliceTotalProjectionRel S F G c z x :=
    (sliceTotalProjection_read S F G c z x).mp hπ
  obtain ⟨_hKz, v, hpzπ⟩ := hπ'
  have hK' : SliceTotalActionRel S F G u z z' := by
    change ((sliceTotalPresheaf S F G).code.read m).act u z z' at hK
    rw [sliceTotalPresheaf_read S F G] at hK
    exact hK
  obtain ⟨x₀, y₀, x₁, y₁, a₀, hpz, hpz', hpa₀, hFact, hGact⟩ := hK'
  obtain ⟨c₀, xTag, _hpo, hpTag, _, _⟩ := hTag
  have hx₀ : x₀ = x := (pair_coordinates hpz hpzπ).1
  subst x₀
  have haEq : a₀ = a := pair_code_unique S.theory.1.1.ext1 hpa₀ hpa
  subst a₀
  have hy₀ : y₀ = y := (pair_coordinates hpz hpTag).2
  subst y₀
  have hy₁ : y₁ = y' := act_unique G.valid.law hGact hG
  subst y₁
  have haE : Hom m (canonicalElementSiteLabels S F).graph.fields od oc a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od oc a at ha
    exact ha
  obtain ⟨d, c', u₀, x₀, w, hpaE, hpod, hpoc, hu, hFactE⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph haE
  have huEq : u₀ = u := (pair_coordinates hpaE hpa).1
  have hxEq : x₀ = x := (pair_coordinates hpaE hpa).2
  subst u₀
  subst x₀
  have hw : w = x₁ := act_unique F.valid.law hFactE hFact
  subst w
  have hFx₁ : (F.code.read m).fib d x₁ :=
    (act_output S.laws F.valid.law hu hFact).2
  have hGy' : (G.code.read m).fib od y' :=
    (act_output (categoryOfElementsSite S F).laws G.valid.law ha hG).2
  exact ⟨d, x₁, hpod, hpz', hFx₁, hGy'⟩

/-- Tagging a represented section is a natural transformation. -/
theorem second_tag_law (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    NatLaw m (categoryOfElementsSite S F).cat
      (G.code.read m) ((fiberAfterTotal S F G).code.read m)
      (SecondTagRel S F G) := by
  constructor
  · intro o y z hTag
    obtain ⟨c, x, hpo, hxy, hFx, hGy⟩ := hTag
    exact ⟨hGy, (fiber_after_total_iff S F G o z).mpr
      ⟨y, c, x, hpo, hxy, hFx, hGy⟩⟩
  · intro o y hy
    obtain ⟨z, hz⟩ := second_tag_exists S F G hy
    exact ⟨z, hz, fun z' hz' => second_tag_unique S F G hz' hz⟩
  · intro od oc a y y' z z' ha hG hTag hL
    exact second_tag_restrict S F G ha hG hTag hL

/-- Untagging is also a natural transformation. -/
theorem second_untag_law (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    NatLaw m (categoryOfElementsSite S F).cat
      ((fiberAfterTotal S F G).code.read m) (G.code.read m)
      (SecondUntagRel S F G) := by
  constructor
  · intro o z y hBack
    obtain ⟨c, x, hpo, hxy, hFx, hGy⟩ := hBack
    exact ⟨(fiber_after_total_iff S F G o z).mpr
      ⟨y, c, x, hpo, hxy, hFx, hGy⟩, hGy⟩
  · intro o z hz
    obtain ⟨y, htag⟩ := (fiber_after_total_iff S F G o z).mp hz
    refine ⟨y, htag, ?_⟩
    intro y' htag'
    obtain ⟨c, x, ho, hpz, _, _⟩ := htag
    obtain ⟨c', x', ho', hpz', _, _⟩ := htag'
    exact (pair_coordinates hpz hpz').2.symm
  · intro od oc a z z' y y' ha hL hBack hG
    exact second_tag_restrict S F G ha hG hBack hL

/-- Both explicit natural-map relations have literal grade-two HU labels. -/
theorem second_tag_rep (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    NRep m 2 (SecondTagRel S F G) := by
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ o y z,
      Triple1 m o y z t ∧ SecondTagRel S F G o y z)
    (by dsimp [SecondTagRel]; fo_fixed)
  exact ⟨n, hn⟩

theorem second_untag_rep (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    NRep m 2 (SecondUntagRel S F G) := by
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ o z y,
      Triple1 m o z y t ∧ SecondUntagRel S F G o z y)
    (by dsimp [SecondUntagRel, SecondTagRel]; fo_fixed)
  exact ⟨n, hn⟩

/-- The two transformations exist in the actual category of coded HU
presheaves, not only in the metatheoretic type-valued category. -/
noncomputable def secondTag (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    G ⟶ fiberAfterTotal S F G :=
  huHomOfRelation (SecondTagRel S F G)
    (second_tag_law S F G) (second_tag_rep S F G)

noncomputable def secondUntag (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    fiberAfterTotal S F G ⟶ G :=
  huHomOfRelation (SecondUntagRel S F G)
    (second_untag_law S F G) (second_untag_rep S F G)

theorem secondTag_read (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (o y z : A) :
    Ter m 2 (secondTag S F G).val o y z ↔ SecondTagRel S F G o y z :=
  huHomOfRelation_read (SecondTagRel S F G)
    (second_tag_law S F G) (second_tag_rep S F G) o y z

theorem secondUntag_read (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (o z y : A) :
    Ter m 2 (secondUntag S F G).val o z y ↔ SecondUntagRel S F G o z y :=
  huHomOfRelation_read (SecondUntagRel S F G)
    (second_untag_law S F G) (second_untag_rep S F G) o z y

/-- Second objectwise isomorphism: Fib(Σ_F G → F) ≅ G, internally
represented at membership grade two. -/
noncomputable def secondReconstructionIso (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    G ≅ fiberAfterTotal S F G where
  hom := secondTag S F G
  inv := secondUntag S F G
  hom_inv_id := by
    apply hu_hom_ext
    intro o y y'
    simp only [hu_comp_read, secondTag_read, secondUntag_read, hu_id_read]
    constructor
    · rintro ⟨z, htag, hback⟩
      obtain ⟨c, x, hpo, hpz, _, hGy⟩ := htag
      obtain ⟨c', x', hpo', hpz', _, _⟩ := hback
      have hy : y = y' := (pair_coordinates hpz hpz').2
      exact ⟨hGy, hy.symm⟩
    · rintro ⟨hy, rfl⟩
      obtain ⟨z, htag⟩ := second_tag_exists S F G hy
      exact ⟨z, htag, htag⟩
  inv_hom_id := by
    apply hu_hom_ext
    intro o z z'
    simp only [hu_comp_read, secondUntag_read, secondTag_read, hu_id_read]
    constructor
    · rintro ⟨y, hback, htag⟩
      have hz : ((fiberAfterTotal S F G).code.read m).fib o z :=
        (fiber_after_total_iff S F G o z).mpr ⟨y, hback⟩
      have hzz' : z = z' := second_tag_unique S F G hback htag
      exact ⟨hz, hzz'.symm⟩
    · rintro ⟨hz, rfl⟩
      obtain ⟨y, htag⟩ := (fiber_after_total_iff S F G o z').mp hz
      exact ⟨y, htag, htag⟩

end MLEST.HUInfinity.ChangeOfSite
