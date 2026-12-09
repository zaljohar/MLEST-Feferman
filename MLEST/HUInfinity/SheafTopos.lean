import MLEST.HUInfinity.SheafClosedStructure
import MLEST.HUInfinity.SheafClassifier

/-!
# The elementary topos of represented HU sheaves

For an `HUSite`, the category of represented HU sheaves has finite limits,
cartesian exponentials, and a subobject classifier. Its inclusion into the
category of represented HU presheaves has the constructed sheafification
left adjoint, and that left adjoint preserves finite limits.

The pinned Mathlib version supplies the component classes rather than a
single elementary-topos class. `IsElementaryTopos` below is a transparent
propositional bundle of those existing classes; it introduces no axiom.
The cartesian monoidal structure is an explicit typeclass parameter, so
the closed structure supplies exponentials for the categorical product.

These conclusions concern the represented internal HU categories built
in this development. They do not identify them with the unrestricted
external categories of all Type-valued presheaves or assert arbitrary
external colimits.

Verification status is recorded in `HU_SHEAFIFICATION_STATUS.md`.
-/

namespace MLEST.HUInfinity.Sheafification

open CategoryTheory CategoryTheory.Limits

universe u v

/-- The standard elementary-topos components, bundled without adding an axiom. -/
class IsElementaryTopos (C : Type u) [Category.{v} C]
    [CartesianMonoidalCategory C] : Prop where
  finiteLimits : HasFiniteLimits C
  closed : Nonempty (MonoidalClosed C)
  classifier : HasSubobjectClassifier C

variable {A : Type} {m : Membership A}

/-- The actual finite limits, exponentials, and classifier constructed above. -/
instance huSheaf_elementaryTopos (S : HUSite m) :
    IsElementaryTopos (HUSheaf S) where
  finiteLimits := inferInstance
  closed := ⟨inferInstance⟩
  classifier := inferInstance

/-- Every represented HU site has an elementary topos of represented HU sheaves. -/
theorem hu_sheaf_topos (S : HUSite m) : IsElementaryTopos (HUSheaf S) :=
  inferInstance

/-- The complete sheafification conclusion for the constructed categories and functors. -/
structure HUSheafificationComplete (S : HUSite m) : Prop where
  topos : IsElementaryTopos (HUSheaf S)
  adjunction : Nonempty (sheafificationFunctor S ⊣ sheafInclusion S)
  leftExact : PreservesFiniteLimits (sheafificationFunctor S)

/-- Sheafification is a left-exact left adjoint into the constructed elementary topos. -/
theorem hu_sheafification_complete (S : HUSite m) : HUSheafificationComplete S where
  topos := hu_sheaf_topos S
  adjunction := ⟨sheafificationAdjunction S⟩
  leftExact := inferInstance

end MLEST.HUInfinity.Sheafification
