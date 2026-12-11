import MLEST.HUInfinity.ChangeOfSiteSheafIso

/-!
# Stage 16: the coherent, represented HU SHEAF slice equivalence

Both restriction functors take *actual represented morphism codes* to
represented morphism codes, and preserve the internal first-membership
sheaf property. Unit and counit are the previous natural graph isomorphisms,
restricted to the full subcategories of sheaf objects.

No global HU object of ALL sheaves is assumed. The category here is Lean's
external presentation of objects carrying individual grade-two HU codes.

SOURCE CANDIDATE ONLY. The imported development and this module have not
been elaborated or checked by the Lean kernel in this environment.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- A category of HU-coded sheaves over an HU-coded base sheaf F. The
    underlying slice is `HUOver`; this full subcategory restricts the
    domains of the slice maps to represented sheaves. -/
def overSheafProperty (S : HUSite m) (F : HUPresheaf S) :
    ObjectProperty (HUOver S F) :=
  fun X => IsSheaf m S.cat S.topology X.obj.code

abbrev HUOverSheaf (S : HUSite m) (F : HUPresheaf S) :=
  (overSheafProperty S F).FullSubcategory

/-- Every sheaf on the represented category-of-elements site has a
    represented dependent-sum sheaf over F. -/
noncomputable def sheafTotalFunctor
    (S : HUSite m) (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code) :
    HUSheaf (categoryOfElementsSite S F) ⥤ HUOverSheaf S F where
  obj G := ⟨(totalToOver S F).obj G.obj,
    sheaf_total_of_sheaf S F G.obj hF G.property⟩
  map {G K} α := ObjectProperty.homMk
    ((totalToOver S F).map α.hom)
  map_id G := by
    apply ObjectProperty.hom_ext
    exact (totalToOver S F).map_id G.obj
  map_comp α β := by
    apply ObjectProperty.hom_ext
    exact (totalToOver S F).map_comp α.hom β.hom

/-- Every represented slice of an HU sheaf is a sheaf on its category
    of elements.  The proof uses the natural reconstruction isomorphism,
    iso-invariance of represented matching-family gluing, and the
    reverse matching-transport theorem, with no unrepresented fibers. -/
theorem sheaf_of_slice_fiber
    (S : HUSite m) (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code)
    (X : HUOver S F)
    (hX : IsSheaf m S.cat S.topology X.obj.code) :
    IsSheaf m (categoryOfElementsSite S F).cat
      (categoryOfElementsSite S F).topology
      (sliceFiberPresheaf S X.arrow).code := by
  have hTotal : IsSheaf m S.cat S.topology
      (sliceTotalPresheaf S F (sliceFiberPresheaf S X.arrow)).code := by
    exact represented_sheaf_of_iso S
      (reconstructedSliceIso S X.arrow) hX
  exact (represented_sheaf_condition_iff S F
    (sliceFiberPresheaf S X.arrow) hF).mpr hTotal

/-- The fiber operation is a represented functor between sheaf categories,
    not just an object assignment. -/
noncomputable def sheafFiberFunctor
    (S : HUSite m) (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code) :
    HUOverSheaf S F ⥤ HUSheaf (categoryOfElementsSite S F) where
  obj X := ⟨(overToFiber S F).obj X.obj,
    sheaf_of_slice_fiber S F hF X.obj X.property⟩
  map {X Y} f := ObjectProperty.homMk
    ((overToFiber S F).map f.hom)
  map_id X := by
    apply ObjectProperty.hom_ext
    exact (overToFiber S F).map_id X.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (overToFiber S F).map_comp f.hom g.hom

/-- The unit of the sheaf equivalence: the existing second reconstruction
    isomorphism, lifted to the full subcategory of HU sheaves. -/
noncomputable def sheafUnitComponent (S : HUSite m)
    (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code)
    (G : HUSheaf (categoryOfElementsSite S F)) :
    G ≅ ((sheafTotalFunctor S F hF) ⋙
      (sheafFiberFunctor S F hF)).obj G where
  hom := ObjectProperty.homMk (secondTag S F G.obj)
  inv := ObjectProperty.homMk (secondUntag S F G.obj)
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    exact (secondReconstructionIso S F G.obj).hom_inv_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    exact (secondReconstructionIso S F G.obj).inv_hom_id

/-- The unit is natural with respect to every represented sheaf map. -/
noncomputable def sheafUnitNatIso (S : HUSite m)
    (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code) :
    𝟭 (HUSheaf (categoryOfElementsSite S F)) ≅
    (sheafTotalFunctor S F hF ⋙ sheafFiberFunctor S F hF) :=
  NatIso.ofComponents (sheafUnitComponent S F hF) (by
    intro G K α
    apply ObjectProperty.hom_ext
    exact (secondTag_natural S F α.hom).symm)

/-- Counit, again constructed from actual grade-two natural map labels
    and their proved inverse equations in the slice. -/
noncomputable def sheafCounitComponent (S : HUSite m)
    (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code)
    (X : HUOverSheaf S F) :
    ((sheafFiberFunctor S F hF) ⋙
      (sheafTotalFunctor S F hF)).obj X ≅ X where
  hom := ObjectProperty.homMk (overReconstructionIso S F X.obj).inv
  inv := ObjectProperty.homMk (overReconstructionIso S F X.obj).hom
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    exact (overReconstructionIso S F X.obj).inv_hom_id
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    exact (overReconstructionIso S F X.obj).hom_inv_id

/-- Natural counit in the represented sheaf slice. -/
noncomputable def sheafCounitNatIso (S : HUSite m)
    (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code) :
    (sheafFiberFunctor S F hF ⋙ sheafTotalFunctor S F hF) ≅
      𝟭 (HUOverSheaf S F) :=
  NatIso.ofComponents (sheafCounitComponent S F hF) (by
    intro X Y f
    apply ObjectProperty.hom_ext
    change ((overToFiber S F ⋙ totalToOver S F).map f.hom) ≫
        (overReconstructionIso S F Y.obj).inv =
      (overReconstructionIso S F X.obj).inv ≫ f.hom
    have hforward : (overReconstructionIso S F X.obj).hom ≫
        ((overToFiber S F ⋙ totalToOver S F).map f.hom) =
        f.hom ≫ (overReconstructionIso S F Y.obj).hom := by
      apply Subtype.ext
      exact reconstructedForward_slice_natural S
        X.obj.arrow Y.obj.arrow f.hom.val f.hom.property
    calc
      ((overToFiber S F ⋙ totalToOver S F).map f.hom) ≫
          (overReconstructionIso S F Y.obj).inv =
        (overReconstructionIso S F X.obj).inv ≫
          ((overReconstructionIso S F X.obj).hom ≫
            ((overToFiber S F ⋙ totalToOver S F).map f.hom)) ≫
              (overReconstructionIso S F Y.obj).inv := by simp
      _ = (overReconstructionIso S F X.obj).inv ≫
            (f.hom ≫ (overReconstructionIso S F Y.obj).hom) ≫
              (overReconstructionIso S F Y.obj).inv := by rw [hforward]
      _ = (overReconstructionIso S F X.obj).inv ≫ f.hom := by
        simp [Category.assoc])

/-- The final triangle identity is the one already proved at the exact
    graph-code level, transported through the fully faithful embeddings. -/
theorem sheaf_triangle (S : HUSite m)
    (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code)
    (G : HUSheaf (categoryOfElementsSite S F)) :
    (sheafTotalFunctor S F hF).map
        ((sheafUnitNatIso S F hF).hom.app G) ≫
      (sheafCounitNatIso S F hF).hom.app
        ((sheafTotalFunctor S F hF).obj G) =
      𝟙 ((sheafTotalFunctor S F hF).obj G) := by
  apply ObjectProperty.hom_ext
  apply Subtype.ext
  exact total_fiber_triangle S F G.obj

/-- Fully assembled grade-two represented sheaf slice equivalence.

    This does NOT assert a single HU object coding ALL the resulting
    sites or categories: each object and morphism has its HU witness.
    A uniformly represented family will require a separate parameter
    coherence theorem, outside the scope of this slice-equivalence proof. -/
noncomputable def representedSheafSliceEquivalence
    (S : HUSite m) (F : HUPresheaf S)
    (hF : IsSheaf m S.cat S.topology F.code) :
    HUSheaf (categoryOfElementsSite S F) ≌ HUOverSheaf S F where
  functor := sheafTotalFunctor S F hF
  inverse := sheafFiberFunctor S F hF
  unitIso := sheafUnitNatIso S F hF
  counitIso := sheafCounitNatIso S F hF
  functor_unitIso_comp := sheaf_triangle S F hF

end MLEST.HUInfinity.ChangeOfSite

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.HUInfinity.Sheafification CategoryTheory

variable {A : Type} {m : Membership A}

/-- User-facing version: the base is supplied as an actual HU sheaf. -/
noncomputable def representedSheafSliceEquivalenceAt
    (S : HUSite m) (F : HUSheaf S) :
    HUSheaf (categoryOfElementsSite S F.obj) ≌ HUOverSheaf S F.obj :=
  representedSheafSliceEquivalence S F.obj F.property

end MLEST.HUInfinity.ChangeOfSite
