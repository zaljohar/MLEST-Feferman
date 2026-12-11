import MLEST.HUInfinity.ChangeOfSiteSliceEquivalence

/-!
The Stage 16 statement fixture shares the represented site and presheaf
constructions. The two admitted declarations supply the expected types to
Comparator and are used exclusively in the challenge export.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.HUInfinity.Sheafification CategoryTheory

theorem represented_sheaf_condition_iff {A : Type} {m : Membership A}
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code) :
    IsSheaf m (categoryOfElementsSite S F).cat (categoryOfElementsSite S F).topology G.code ↔
      IsSheaf m S.cat S.topology (sliceTotalPresheaf S F G).code := by
  sorry

def overSheafProperty {A : Type} {m : Membership A}
    (S : HUSite m) (F : HUPresheaf S) : ObjectProperty (HUOver S F) :=
  fun X => IsSheaf m S.cat S.topology X.obj.code

abbrev HUOverSheaf {A : Type} {m : Membership A}
    (S : HUSite m) (F : HUPresheaf S) :=
  (overSheafProperty S F).FullSubcategory

noncomputable def representedSheafSliceEquivalenceAt {A : Type} {m : Membership A}
    (S : HUSite m) (F : HUSheaf S) :
    HUSheaf (categoryOfElementsSite S F.obj) ≌ HUOverSheaf S F.obj := by
  sorry

end MLEST.HUInfinity.ChangeOfSite
