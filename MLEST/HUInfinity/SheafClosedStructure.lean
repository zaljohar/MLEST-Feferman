import MLEST.HUInfinity.SheafCartesianClosed
import MLEST.HUInfinity.SheafLeftExact

/-!
# Cartesian closed structure on represented HU sheaves

The ambient cartesian closed structure consists of the actual HU graph
constructions in `SheafExponentials`. The already proved finite-limit
preservation makes the represented reflective subcategory an exponential
ideal. Mathlib's generic reflective-subcategory theorem then constructs
the sheaf exponential right adjoints.
-/

namespace MLEST.HUInfinity.Sheafification

open CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A}

noncomputable instance huSheaf_monoidalClosed (S : HUSite m) :
    MonoidalClosed (HUSheaf S) := by
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (reflector (sheafInclusion S)) := by
    change PreservesLimitsOfShape (Discrete WalkingPair) (sheafificationFunctor S)
    infer_instance
  exact cartesianClosedOfReflective (sheafInclusion S)

end MLEST.HUInfinity.Sheafification
