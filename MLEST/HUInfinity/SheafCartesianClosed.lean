import MLEST.HUInfinity.SheafExponentials
import MLEST.HUInfinity.SheafFiniteLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Ideal

/-!
# Cartesian closed structure on represented HU presheaves

The closed structure is obtained from the already constructed actual
exponential objects and actual curry/uncurry graph labels. This module
only packages their proved universal property into Mathlib's adjunction
and monoidal-closed interfaces.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

variable {A : Type} {m : Membership A} {S : HUSite m}

theorem hu_whiskerRight_eq {X Y F : HUPresheaf S} (q : X ⟶ Y) :
    q ▷ F = huProdLift (huFst X F ≫ q) (huSnd X F) := by
  apply huProduct_hom_ext
  · change q ▷ F ≫ fst Y F = _
    simp only [whiskerRight_fst, huProdLift_fst]
    rfl
  · change q ▷ F ≫ snd Y F = _
    simp only [whiskerRight_snd, huProdLift_snd]
    rfl

theorem huUncurry_eq_whisker {X F G : HUPresheaf S} (q : X ⟶ huExponential F G) :
    huUncurry q = (q ▷ F) ≫ huEvaluation F G := by
  rw [hu_whiskerRight_eq]
  rfl

theorem huUncurry_natural {X' X F G : HUPresheaf S}
    (f : X' ⟶ X) (q : X ⟶ huExponential F G) :
    huUncurry (f ≫ q) = (f ▷ F) ≫ huUncurry q := by
  simp only [huUncurry_eq_whisker, comp_whiskerRight, Category.assoc]

theorem huCurry_natural {X' X F G : HUPresheaf S}
    (f : X' ⟶ X) (n : huProduct X F ⟶ G) :
    huCurry ((f ▷ F) ≫ n) = f ≫ huCurry n := by
  apply huUncurry_injective
  rw [huUncurry_huCurry, huUncurry_natural, huUncurry_huCurry]

noncomputable def huExponentialFunctor (F : HUPresheaf S) :
    HUPresheaf S ⥤ HUPresheaf S :=
  Adjunction.rightAdjointOfEquiv
    (F := tensorRight F) (G_obj := huExponential F)
    (fun X G => huExponentialEquiv X F G)
    (fun X' X G f g => huCurry_natural f g)

noncomputable def huExponentialAdjunction (F : HUPresheaf S) :
    tensorRight F ⊣ huExponentialFunctor F :=
  Adjunction.adjunctionOfEquivRight
    (F := tensorRight F) (G_obj := huExponential F)
    (fun X G => huExponentialEquiv X F G)
    (fun X' X G f g => huCurry_natural f g)

noncomputable instance huPresheaf_braided (S : HUSite m) :
    BraidedCategory (HUPresheaf S) := .ofCartesianMonoidalCategory

/-- Every represented HU presheaf is closed for the actual represented
cartesian product. The right adjoint has the constructed HU exponentials. -/
noncomputable instance huPresheaf_monoidalClosed (S : HUSite m) :
    MonoidalClosed (HUPresheaf S) where
  closed F :=
    { rightAdj := huExponentialFunctor F
      adj := (huExponentialAdjunction F).ofNatIsoLeft
        (BraidedCategory.tensorLeftIsoTensorRight F).symm }

end MLEST.HUInfinity.Sheafification
