import MLEST.HUInfinity.SheafComposition
import MLEST.HUInfinity.SheafPlusGluing
import MLEST.HUInfinity.SheafPlusUniversal

/-!
# Internal HU sheafification

Two actual plus constructions produce a sheaf, and their represented
units compose to its universal map. Every presheaf and natural map in the
conclusion is a finite tuple of actual HU graph labels. The result uses
the original UnlimitedTheory, with no extra Replacement, choice, or
sheafification premise.

The exact verification scope is recorded in HU_SHEAFIFICATION_STATUS.md.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- Every represented presheaf on an HU internal site has an actual
represented associated sheaf with the full unique-factorization property.
The sheaf is the plus construction applied twice. -/
theorem hu_has_sheafification (U : UnlimitedTheory m) : HasSheafification m := by
  intro C L hC0 hC1 J hJ F HF
  obtain ⟨M₁, r₁, q₁, p₁, G, H₁, HG, hG⟩ :=
    hu_plus_presheaf U L hC0 hC1 hJ HF
  obtain ⟨M₂, r₂, q₂, p₂, S, H₂, HS, hS⟩ :=
    hu_plus_presheaf U L hC0 hC1 hJ HG
  have sepG : IsSeparated m C J G :=
    plus_isSeparated U L hC1 hJ HF H₁ hG
  have sheafS : IsSheaf m C J S :=
    plus_isSheaf_of_separated U L hC1 hJ HG H₂ hS sepG
  obtain ⟨eta₁, Heta₁, heta₁⟩ := hu_plus_unit U L hC0 hC1 hJ HF H₁ hG
  obtain ⟨eta₂, Heta₂, heta₂⟩ := hu_plus_unit U L hC0 hC1 hJ HG H₂ hS
  obtain ⟨eta, Heta, heta⟩ :=
    hu_natural_composite U L hC0 HF HG HS Heta₁ Heta₂
  refine ⟨S, eta, ⟨HS, sheafS, Heta, ?_⟩⟩
  intro B HB sheafB a Ha
  obtain ⟨b₁, hb₁, unique₁⟩ :=
    plus_universal U L hC0 hC1 hJ HF HB sheafB Ha H₁ hG heta₁
  obtain ⟨b₂, hb₂, unique₂⟩ :=
    plus_universal U L hC0 hC1 hJ HG HB sheafB hb₁.1 H₂ hS heta₂
  have hcomp : CompositeCode m eta b₂ a :=
    (composite_code_assoc heta hb₂.2).mpr hb₁.2
  refine ⟨b₂, ⟨hb₂.1, hcomp⟩, ?_⟩
  rintro b' ⟨Hb', hcomp'⟩
  obtain ⟨k, Hk, hk⟩ := hu_natural_composite U L hC0 HG HS HB Heta₂ Hb'
  have hfirst : CompositeCode m eta₁ k a :=
    (composite_code_assoc heta hk).mp hcomp'
  have hkEq : k = b₁ := unique₁ k ⟨Hk, hfirst⟩
  subst k
  exact unique₂ b' ⟨Hb', hk⟩

end MLEST.HUInfinity.Sheafification
