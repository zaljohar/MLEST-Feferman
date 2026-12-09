import MLEST.HUInfinity.SheafMatching

/-!
# Composition of represented HU natural maps

Verification status is recorded in `HU_SHEAFIFICATION_STATUS.md`.
Composition is an actual HU ternary graph, obtained by the existing
fixed-container comprehension. Its naturality follows from the original
relational composition theorem. Associativity below is an exact equation
of represented graph readouts, with no new categorical law assumed.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- The composite of two represented HU natural maps is represented by
an actual HU graph, with its complete natural-transformation laws. -/
theorem hu_natural_composite (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects)
    {F G H : PresheafCode A} (HF : PresheafOn m C F)
    (HG : PresheafOn m C G) (HH : PresheafOn m C H)
    {n k : A} (Hn : NaturalCode m C F G n) (Hk : NaturalCode m C G H k) :
    ∃ t, NaturalCode m C F H t ∧ CompositeCode m n k t := by
  have L2 := U.1.1.levels 2 le_rfl
  have Ht : ∃ t, ExactTer m 2 t (CompN (Ter m 2 n) (Ter m 2 k)) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨t, ht⟩ := Ht
  have law := compN_law L HF.law HG.law HH.law Hn.law Hk.law
  have htu : HU m t := by
    apply hu_exact_ter L2.comp L2.uc U.1.1.ext1 ht
    intro c x y h
    obtain ⟨hx, hy⟩ := law.typed c x y h
    exact ⟨hu_member2 hC0 (HF.law.typedFib c x hx),
      presheaf_value_hu HF hx, presheaf_value_hu HH hy⟩
  have read : ∀ c x y, Ter m 2 t c x y ↔
      CompN (Ter m 2 n) (Ter m 2 k) c x y := ter_read U.1.2.1 ht
  have eq : Ter m 2 t = CompN (Ter m 2 n) (Ter m 2 k) := by
    funext c x y
    exact propext (read c x y)
  refine ⟨t, ⟨htu, ?_, ?_⟩, read⟩
  · rw [eq]
    exact ht
  · rw [eq]
    exact law

/-- Reassociate three actual represented map readouts. The two supplied
inner composite labels need only satisfy their exact composite equations. -/
theorem composite_code_assoc {a b c ab bc n : A}
    (hab : CompositeCode m a b ab) (hbc : CompositeCode m b c bc) :
    CompositeCode m ab c n ↔ CompositeCode m a bc n := by
  constructor
  · intro h d x z
    refine (h d x z).trans ?_
    constructor
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨w, hxw, hwy⟩ := (hab d x y).mp hxy
      exact ⟨w, hxw, (hbc d w z).mpr ⟨y, hwy, hyz⟩⟩
    · rintro ⟨w, hxw, hwz⟩
      obtain ⟨y, hwy, hyz⟩ := (hbc d w z).mp hwz
      exact ⟨y, (hab d x y).mpr ⟨w, hxw, hwy⟩, hyz⟩
  · intro h d x z
    refine (h d x z).trans ?_
    constructor
    · rintro ⟨w, hxw, hwz⟩
      obtain ⟨y, hwy, hyz⟩ := (hbc d w z).mp hwz
      exact ⟨y, (hab d x y).mpr ⟨w, hxw, hwy⟩, hyz⟩
    · rintro ⟨y, hxy, hyz⟩
      obtain ⟨w, hxw, hwy⟩ := (hab d x y).mp hxy
      exact ⟨w, hxw, (hbc d w z).mpr ⟨y, hwy, hyz⟩⟩

end MLEST.HUInfinity.Sheafification
