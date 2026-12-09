import MLEST.HUInfinity.SheafCategories
import Mathlib.CategoryTheory.Adjunction.Reflective

/-!
# The represented HU sheaf reflection as a bundled adjunction

The previously proved associated-sheaf universal property determines the
action on actual represented morphisms. This module packages that action
as a Mathlib functor and proves its adjunction with the fully faithful
inclusion of represented HU sheaves.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open CategoryTheory

variable {A : Type} {m : Membership A} {S : HUSite m}

/-- The existing literal-code universal property, expressed with the
bundled categories. Every arrow here still carries an actual label. -/
theorem exists_hu_reflection (F : HUPresheaf S) :
    ∃ B : HUSheaf S, ∃ eta : F ⟶ B.obj,
      ∀ G : HUSheaf S, ∀ f : F ⟶ G.obj,
        ∃! g : B.obj ⟶ G.obj, eta ≫ g = f := by
  obtain ⟨B, eta, H⟩ := hu_has_sheafification S.theory S.cat S.laws
    S.objects_hu S.arrows_hu S.topology S.topology_laws F.code F.valid
  let B' : HUSheaf S := ⟨⟨B, H.presheaf⟩, H.sheaf⟩
  let eta' : F ⟶ B'.obj := ⟨eta, H.unit⟩
  refine ⟨B', eta', ?_⟩
  intro G f
  obtain ⟨g, hg, unique⟩ := H.universal G.obj.code G.obj.valid G.property f.val f.property
  let g' : B'.obj ⟶ G.obj := ⟨g, hg.1⟩
  refine ⟨g', (hu_composite_iff eta' g' f).mp hg.2, ?_⟩
  intro k hk
  apply Subtype.ext
  exact unique k.val ⟨k.property, (hu_composite_iff eta' k f).mpr hk⟩

noncomputable def reflectedSheaf (F : HUPresheaf S) : HUSheaf S :=
  Classical.choose (exists_hu_reflection F)

noncomputable def reflectionUnit (F : HUPresheaf S) : F ⟶ (reflectedSheaf F).obj :=
  Classical.choose (Classical.choose_spec (exists_hu_reflection F))

theorem reflectionUniversal (F : HUPresheaf S) (G : HUSheaf S)
    (f : F ⟶ G.obj) :
    ∃! g : (reflectedSheaf F).obj ⟶ G.obj, reflectionUnit F ≫ g = f :=
  Classical.choose_spec (Classical.choose_spec (exists_hu_reflection F)) G f

noncomputable def reflectionLift {F : HUPresheaf S} {G : HUSheaf S}
    (f : F ⟶ G.obj) : reflectedSheaf F ⟶ G :=
  ObjectProperty.homMk (Classical.choose (reflectionUniversal F G f))

@[simp]
theorem reflectionLift_fac {F : HUPresheaf S} {G : HUSheaf S}
    (f : F ⟶ G.obj) : reflectionUnit F ≫ (reflectionLift f).hom = f :=
  (Classical.choose_spec (reflectionUniversal F G f)).1

/-- The universal unit detects equality of morphisms out of the
associated sheaf. -/
theorem reflection_hom_ext {F : HUPresheaf S} {G : HUSheaf S}
    {f g : reflectedSheaf F ⟶ G}
    (h : reflectionUnit F ≫ f.hom = reflectionUnit F ≫ g.hom) : f = g := by
  apply ObjectProperty.hom_ext
  obtain ⟨k, _hk, unique⟩ := reflectionUniversal F G (reflectionUnit F ≫ g.hom)
  exact (unique f.hom h).trans (unique g.hom rfl).symm

noncomputable def reflectionMap {F G : HUPresheaf S} (f : F ⟶ G) :
    reflectedSheaf F ⟶ reflectedSheaf G :=
  reflectionLift (f ≫ reflectionUnit G)

@[simp]
theorem reflectionMap_fac {F G : HUPresheaf S} (f : F ⟶ G) :
    reflectionUnit F ≫ (reflectionMap f).hom = f ≫ reflectionUnit G :=
  reflectionLift_fac _

/-- The associated-sheaf functor acts on actual coded natural maps by
their unique universal extensions. -/
noncomputable def sheafificationFunctor (S : HUSite m) : HUPresheaf S ⥤ HUSheaf S where
  obj := reflectedSheaf
  map := reflectionMap
  map_id F := by
    apply reflection_hom_ext
    simp
  map_comp f g := by
    apply reflection_hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom]
    rw [reflectionMap_fac, ← Category.assoc, reflectionMap_fac]
    simp only [Category.assoc, reflectionMap_fac]

noncomputable def sheafificationHomEquiv (F : HUPresheaf S) (G : HUSheaf S) :
    ((sheafificationFunctor S).obj F ⟶ G) ≃ (F ⟶ (sheafInclusion S).obj G) where
  toFun f := reflectionUnit F ≫ f.hom
  invFun f := reflectionLift f
  left_inv f := by
    apply reflection_hom_ext
    exact reflectionLift_fac _
  right_inv f := reflectionLift_fac f

/-- The represented internal sheafification is left adjoint to the full
inclusion, as an actual Mathlib `Adjunction`. -/
noncomputable def sheafificationAdjunction (S : HUSite m) :
    sheafificationFunctor S ⊣ sheafInclusion S :=
  Adjunction.mkOfHomEquiv {
    homEquiv := sheafificationHomEquiv
    homEquiv_naturality_left_symm := by
      intro X' X Y f g
      apply reflection_hom_ext
      change reflectionUnit X' ≫ (reflectionLift (f ≫ g)).hom =
        reflectionUnit X' ≫ ((reflectionMap f).hom ≫ (reflectionLift g).hom)
      rw [reflectionLift_fac, ← Category.assoc, reflectionMap_fac,
        Category.assoc, reflectionLift_fac]
    homEquiv_naturality_right := by
      intro X Y Y' f g
      change reflectionUnit X ≫ (f.hom ≫ g.hom) =
        (reflectionUnit X ≫ f.hom) ≫ g.hom
      exact (Category.assoc _ _ _).symm }

/-- The inclusion is a fully faithful right adjoint, so the represented
HU sheaves form a reflective subcategory. -/
noncomputable instance sheafInclusion_reflective (S : HUSite m) :
    Reflective (sheafInclusion S) where
  L := sheafificationFunctor S
  adj := sheafificationAdjunction S

end MLEST.HUInfinity.Sheafification
