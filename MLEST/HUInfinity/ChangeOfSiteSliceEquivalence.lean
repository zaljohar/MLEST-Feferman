import MLEST.HUInfinity.ChangeOfSiteSliceMorphismNaturality
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.Equivalence

/-!
# Stage 14: assemble the represented presheaf slice functors

The category below is the literal slice of the previously constructed
category of HU-coded presheaves: its arrows are pairs of actual grade-two
natural-map labels and commuting-triangle certificates.

This file does not pretend a global HU *set* of all slice objects exists.
The external Lean category packages a grade-two representation for each
individual object and morphism.

SOURCE CANDIDATE ONLY: the imported source has not been kernel compiled.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- The literal slice category of represented presheaves over F. -/
structure HUOver (S : HUSite m) (F : HUPresheaf S) where
  obj : HUPresheaf S
  arrow : obj ⟶ F

/-- Morphisms in the slice: a coded natural map and the triangle equation. -/
abbrev HUOverHom {S : HUSite m} {F : HUPresheaf S}
    (X Y : HUOver S F) :=
  { f : X.obj ⟶ Y.obj // f ≫ Y.arrow = X.arrow }

noncomputable instance huOverCategory (S : HUSite m) (F : HUPresheaf S) :
    Category (HUOver S F) where
  Hom X Y := HUOverHom X Y
  id X := ⟨𝟙 X.obj, by simp⟩
  comp f g := ⟨f.val ≫ g.val, by
    calc
      (f.val ≫ g.val) ≫ _ = f.val ≫ (g.val ≫ _) := Category.assoc _ _ _
      _ = f.val ≫ _ := by rw [g.property]
      _ = _ := f.property⟩
  id_comp := by
    intro X Y f
    apply Subtype.ext
    exact Category.id_comp f.val
  comp_id := by
    intro X Y f
    apply Subtype.ext
    exact Category.comp_id f.val
  assoc := by
    intro W X Y Z f g h
    apply Subtype.ext
    exact Category.assoc f.val g.val h.val

/-- The tagged total-fiber construction, now on both objects and arrows. -/
noncomputable def totalToOver (S : HUSite m) (F : HUPresheaf S) :
    HUPresheaf (categoryOfElementsSite S F) ⥤ HUOver S F where
  obj G := ⟨sliceTotalPresheaf S F G, sliceTotalProjection S F G⟩
  map α := ⟨totalMorphism S F α, totalMorphism_over S F α⟩
  map_id G := by
    apply Subtype.ext
    exact totalMorphism_id S F G
  map_comp α β := by
    apply Subtype.ext
    exact totalMorphism_comp S F α β

/-- The inverse fiber construction, now on slice arrows as well. -/
noncomputable def overToFiber (S : HUSite m) (F : HUPresheaf S) :
    HUOver S F ⥤ HUPresheaf (categoryOfElementsSite S F) where
  obj X := sliceFiberPresheaf S X.arrow
  map := fun {X Y} f =>
    fiberMorphism S X.arrow Y.arrow f.val f.property
  map_id X := by
    exact fiberMorphism_id S X.arrow
  map_comp f g := by
    exact fiberMorphism_comp S _ _ _ f.val g.val f.property g.property


/-- The first objectwise isomorphism, now an isomorphism *in the slice*. -/
noncomputable def overReconstructionIso (S : HUSite m) (F : HUPresheaf S)
    (X : HUOver S F) :
    X ≅ ((overToFiber S F) ⋙ (totalToOver S F)).obj X where
  hom := ⟨reconstructedForward S X.arrow, reconstructedForward_over S X.arrow⟩
  inv := ⟨reconstructedBackward S X.arrow, reconstructedBackward_over S X.arrow⟩
  hom_inv_id := by
    apply Subtype.ext
    exact (reconstructedSliceIso S X.arrow).hom_inv_id
  inv_hom_id := by
    apply Subtype.ext
    exact (reconstructedSliceIso S X.arrow).inv_hom_id

/-- Natural reconstruction on all coded slice arrows (Stage 13 naturality). -/
noncomputable def overReconstructionNatIso (S : HUSite m) (F : HUPresheaf S) :
    𝟭 (HUOver S F) ≅ (overToFiber S F ⋙ totalToOver S F) :=
  NatIso.ofComponents (overReconstructionIso S F) (by
    intro X Y f
    apply Subtype.ext
    exact (reconstructedForward_slice_natural S X.arrow Y.arrow
      f.val f.property).symm)

/-- Natural reconstruction for presheaves on the category of elements. -/
noncomputable def fiberReconstructionNatIso (S : HUSite m) (F : HUPresheaf S) :
    𝟭 (HUPresheaf (categoryOfElementsSite S F)) ≅
      (totalToOver S F ⋙ overToFiber S F) :=
  NatIso.ofComponents (secondReconstructionIso S F) (by
    intro G K α
    exact (secondTag_natural S F α).symm)

/-- The remaining triangle equation is not automatic from two arbitrary
    natural isomorphisms. It is proved using the *actual primitive-pair
    tags*, with no choice of external sections. -/
theorem total_fiber_triangle (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    totalMorphism S F (secondTag S F G) ≫
      reconstructedBackward S (sliceTotalProjection S F G) =
    𝟙 (sliceTotalPresheaf S F G) := by
  apply hu_hom_ext
  intro c z w
  rw [hu_comp_read (totalMorphism S F (secondTag S F G)) (reconstructedBackward S (sliceTotalProjection S F G)) c z w]
  simp only [totalMorphism_read, reconstructedBackward_read,
    hu_id_read, sliceTotalPresheaf_read S F G]
  constructor
  · rintro ⟨mid, ⟨hSrc, x, y, y', o, hpz, hpmid, hpo, htag⟩,
      ⟨x', hproj, hpmid'⟩⟩
    obtain ⟨c', x₀, hpo', hxy, _hFx, _hGy⟩ :=
      (secondTag_read S F G o y y').mp htag
    have hx₀ : x₀ = x := (pair_coordinates hpo' hpo).2
    subst x₀
    have hyz : y' = z := pair_code_unique S.theory.1.1.ext1 hxy hpz
    have hyw : y' = w := (pair_coordinates hpmid hpmid').2
    exact ⟨hSrc, hyw.symm.trans hyz⟩
  · rintro ⟨hSrc, hw⟩
    subst w
    obtain ⟨x, y, o, hpz, hpo, hFx, hGy⟩ := hSrc
    obtain ⟨mid, hpmid⟩ := exists_pair S.theory.1.2.1 x z
    have htag : SecondTagRel S F G o y z :=
      ⟨c, x, hpo, hpz, hFx, hGy⟩
    have htotal : TotalMorphismRel S F (secondTag S F G) c z mid :=
      ⟨⟨x, y, o, hpz, hpo, hFx, hGy⟩, x, y, z, o, hpz,
        hpmid, hpo, (secondTag_read S F G o y z).mpr htag⟩
    have hproj : Ter m 2 (sliceTotalProjection S F G).val c z x :=
      (sliceTotalProjection_read S F G c z x).mpr
        ⟨⟨x, y, o, hpz, hpo, hFx, hGy⟩, y, hpz⟩
    have hback : ReconstructBackwardRel S
        (sliceTotalProjection S F G) c mid z := ⟨x, hproj, hpmid⟩
    exact ⟨mid, htotal, hback⟩
/-- The category equivalence between the *represented* presheaf category
    on the element site and the *represented* slice category. -/
noncomputable def representedPresheafSliceEquivalence
    (S : HUSite m) (F : HUPresheaf S) :
    HUPresheaf (categoryOfElementsSite S F) ≌ HUOver S F where
  functor := totalToOver S F
  inverse := overToFiber S F
  unitIso := fiberReconstructionNatIso S F
  counitIso := (overReconstructionNatIso S F).symm
  functor_unitIso_comp := by
    intro G
    apply Subtype.ext
    exact total_fiber_triangle S F G

end MLEST.HUInfinity.ChangeOfSite
