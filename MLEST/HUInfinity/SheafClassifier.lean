import MLEST.HUInfinity.SheafCharacteristic
import MLEST.HUInfinity.SheafPullbackFibers
import MLEST.HUInfinity.SheafEvaluation
import Mathlib.CategoryTheory.Subobject.Classifier.Defs

/-!
# The actual subobject classifier of represented HU sheaves

Truth selects the maximal sieve. The characteristic square is proved by
constructing its represented lifts. Uniqueness uses the established
fiberwise evaluation of categorical pullbacks and represented restriction.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A} {S : HUSite m}

def TruthRelation (S : HUSite m) : NRel A :=
  fun c x s => ((huTerminal S).code.read m).fib c x ∧ MaximalSieve m S.cat c s

theorem truth_law (S : HUSite m) :
    NatLaw m S.cat ((huTerminal S).code.read m) ((omegaPresheaf S).code.read m)
      (TruthRelation S) := by
  constructor
  · rintro c x s ⟨hx, hs⟩
    refine ⟨hx, ?_⟩
    rw [omega_read]
    exact ⟨(huTerminal S).valid.law.typedFib c x hx, maximal_closed hs⟩
  · intro c x hx
    obtain ⟨s, _hsu, hs, _hss⟩ := maximal_exists S.theory S.laws S.arrows_hu c
    exact ⟨s, ⟨hx, hs⟩, fun t ht => maximal_unique S.theory.1.1.ext1 ht.2 hs⟩
  · rintro c d u x x' s t hu hx ⟨_hxd, hs⟩ hst
    have ht := (omega_act_pullback (omega_read S) hu hst).2
    have hus : m 1 u s := (hs u).mpr ⟨(graph_endpoints S.laws.1 hu.1).1, hu.2⟩
    exact ⟨(act_output S.laws (huTerminal S).valid.law hu hx).2,
      pullback_maximal_of_member S.laws hu (maximal_is_sieve S.laws hs) hus ht⟩

theorem truth_rep (S : HUSite m) : NRep m 2 (TruthRelation S) := by
  apply fixed_comprehend (S.theory.2.1 2 le_rfl)
  fo_fixed

noncomputable def sheafTruth (S : HUSite m) : huSheafTerminal S ⟶ omegaSheaf S :=
  ObjectProperty.homMk (huHomOfRelation (TruthRelation S) (truth_law S) (truth_rep S))

theorem sheafTruth_read (S : HUSite m) (c x s : A) :
    Ter m 2 (sheafTruth S).hom.val c x s ↔
      ((huTerminal S).code.read m).fib c x ∧ MaximalSieve m S.cat c s :=
  huHomOfRelation_read (TruthRelation S) (truth_law S) (truth_rep S) c x s

theorem terminal_fiber_unique (c : A) (x y : Fiber (huTerminal S) c) : x = y := by
  apply Subtype.ext
  have hx : x.val = huZero S := (Eq.mp
    (congrArg (fun D : PData A => D.fib c x.val) (huTerminal_read S)) x.property).2
  have hy : y.val = huZero S := (Eq.mp
    (congrArg (fun D : PData A => D.fib c y.val) (huTerminal_read S)) y.property).2
  exact hx.trans hy.symm

theorem characteristic_square {F G : HUSheaf S} (f : F ⟶ G) [Mono f] :
    f ≫ characteristicMap f = huSheafToTerminal F ≫ sheafTruth S := by
  apply ObjectProperty.hom_ext
  apply hom_ext_app
  intro c x
  change homApp (f.hom ≫ (characteristicMap f).hom) c x =
    homApp ((huSheafToTerminal F).hom ≫ (sheafTruth S).hom) c x
  simp only [homApp_comp]
  apply Subtype.ext
  have hs := (characteristicMap_read f c _ _).mp
    (homApp_spec (characteristicMap f).hom c (homApp f.hom c x))
  have ht := (sheafTruth_read S c _ _).mp
    (homApp_spec (sheafTruth S).hom c (homApp (huSheafToTerminal F).hom c x))
  exact maximal_unique S.theory.1.1.ext1
    ((characteristic_maximal_iff f.hom hs.1 hs.2).mpr ⟨x.val, homApp_spec f.hom c x⟩) ht.2

theorem characteristic_isPullback {F G : HUSheaf S} (f : F ⟶ G) [Mono f] :
    IsPullback f (huSheafToTerminal F) (characteristicMap f) (sheafTruth S) := by
  apply sheaf_isPullback_of_fibers (characteristic_square f)
  intro c y o he
  have hs := (characteristicMap_read f c _ _).mp (homApp_spec (characteristicMap f).hom c y)
  have ht := (sheafTruth_read S c _ _).mp (homApp_spec (sheafTruth S).hom c o)
  have hmax : MaximalSieve m S.cat c (homApp (characteristicMap f).hom c y).val :=
    (congrArg Subtype.val he).symm ▸ ht.2
  obtain ⟨x, hx⟩ := (characteristic_maximal_iff f.hom y.property hs.2).mp hmax
  let xx : Fiber F.obj c := ⟨x, (f.hom.property.law.typed c x y.val hx).1⟩
  refine ⟨xx, ⟨(homApp_eq_iff f.hom c xx y).mpr hx,
    terminal_fiber_unique c _ _⟩, ?_⟩
  rintro z ⟨hz, _⟩
  exact sheaf_mono_fiber_injective f c (hz.trans ((homApp_eq_iff f.hom c xx y).mpr hx).symm)

/-- Any pullback presentation against truth detects exactly the image of
the supplied monomorphism in each fiber. -/
theorem pullback_truth_maximal_iff {F G : HUSheaf S} (f : F ⟶ G)
    (χ : G ⟶ omegaSheaf S)
    (H : IsPullback f (huSheafToTerminal F) χ (sheafTruth S))
    {c y s : A} (hy : (G.obj.code.read m).fib c y)
    (hχ : Ter m 2 χ.hom.val c y s) :
    MaximalSieve m S.cat c s ↔ ∃ x, Ter m 2 f.hom.val c x y := by
  have hc := G.obj.valid.law.typedFib c y hy
  let yy : Fiber G.obj c := ⟨y, hy⟩
  have ho : ((huTerminal S).code.read m).fib c (huZero S) := by
    rw [huTerminal_read]
    exact ⟨hc, rfl⟩
  let oo : Fiber (huSheafTerminal S).obj c := ⟨huZero S, ho⟩
  constructor
  · intro hmax
    have htruth := (sheafTruth_read S c _ _).mp (homApp_spec (sheafTruth S).hom c oo)
    have hχeq := (homApp_eq_iff χ.hom c yy
      ⟨s, (χ.hom.property.law.typed c y s hχ).2⟩).mpr hχ
    have he : homApp χ.hom c yy = homApp (sheafTruth S).hom c oo := by
      apply Subtype.ext
      exact (congrArg Subtype.val hχeq).trans
        (maximal_unique S.theory.1.1.ext1 hmax htruth.2)
    obtain ⟨x, hx, _⟩ := sheaf_pullback_fiber H c hc yy oo he
    exact ⟨x.val, (homApp_eq_iff f.hom c x yy).mp hx.1⟩
  · rintro ⟨x, hx⟩
    let xx : Fiber F.obj c := ⟨x, (f.hom.property.law.typed c x y hx).1⟩
    have hfx : homApp f.hom c xx = yy := (homApp_eq_iff f.hom c xx yy).mpr hx
    have he := congrArg (fun k => homApp k.hom c xx) H.w
    change homApp (f.hom ≫ χ.hom) c xx =
      homApp ((huSheafToTerminal F).hom ≫ (sheafTruth S).hom) c xx at he
    simp only [homApp_comp, hfx] at he
    have hχeq := (homApp_eq_iff χ.hom c yy
      ⟨s, (χ.hom.property.law.typed c y s hχ).2⟩).mpr hχ
    have ht := (sheafTruth_read S c _ _).mp
      (homApp_spec (sheafTruth S).hom c (homApp (huSheafToTerminal F).hom c xx))
    have he' : (homApp (sheafTruth S).hom c (homApp (huSheafToTerminal F).hom c xx)).val = s :=
      congrArg Subtype.val (he.symm.trans hχeq)
    exact Eq.mp (congrArg (fun t => MaximalSieve m S.cat c t) he') ht.2

theorem pullback_truth_characteristic {F G : HUSheaf S} (f : F ⟶ G)
    (χ : G ⟶ omegaSheaf S)
    (H : IsPullback f (huSheafToTerminal F) χ (sheafTruth S))
    {c y s : A} (hy : (G.obj.code.read m).fib c y)
    (hχ : Ter m 2 χ.hom.val c y s) : CharacteristicSieve f.hom c y s := by
  have hsf := (χ.hom.property.law.typed c y s hχ).2
  have hs : ClosedSieve S c s := (omega_read S ▸ hsf).2
  intro u
  constructor
  · intro hus
    obtain ⟨_ha, d, hu⟩ := hs.sieve.typed u hus
    obtain ⟨z, hyz, _⟩ := G.obj.valid.law.total d c u y hu hy
    obtain ⟨t, hst, _⟩ := (omegaPresheaf S).valid.law.total d c u s hu hsf
    have hzt := χ.hom.property.law.natural d c u y z s t hu hyz hχ hst
    have hp := (omega_act_pullback (omega_read S) hu hst).2
    have htmax := pullback_maximal_of_member S.laws hu hs.sieve hus hp
    obtain ⟨x, hx⟩ := (pullback_truth_maximal_iff f χ H
      (act_output S.laws G.obj.valid.law hu hyz).2 hzt).mp htmax
    exact ⟨d, x, z, hu, hx, hyz⟩
  · rintro ⟨d, x, z, hu, hx, hyz⟩
    obtain ⟨t, hst, _⟩ := (omegaPresheaf S).valid.law.total d c u s hu hsf
    have hzt := χ.hom.property.law.natural d c u y z s t hu hyz hχ hst
    have hp := (omega_act_pullback (omega_read S) hu hst).2
    have htmax := (pullback_truth_maximal_iff f χ H
      (act_output S.laws G.obj.valid.law hu hyz).2 hzt).mpr ⟨x, hx⟩
    exact member_of_pullback_maximal hu hp htmax

theorem characteristic_unique_map {F G : HUSheaf S} (f : F ⟶ G) [Mono f]
    (χ : G ⟶ omegaSheaf S)
    (H : IsPullback f (huSheafToTerminal F) χ (sheafTruth S)) : χ = characteristicMap f := by
  apply ObjectProperty.hom_ext
  apply hom_ext_app
  intro c y
  apply Subtype.ext
  have hs := pullback_truth_characteristic f χ H y.property (homApp_spec χ.hom c y)
  have ht := (characteristicMap_read f c _ _).mp (homApp_spec (characteristicMap f).hom c y)
  exact characteristic_unique hs ht.2

/-- An actual Mathlib classifier, with the terminal sheaf as domain of truth. -/
noncomputable def huSheafClassifier (S : HUSite m) : Subobject.Classifier (HUSheaf S) where
  Ω₀ := huSheafTerminal S
  Ω := omegaSheaf S
  truth := sheafTruth S
  mono_truth := (huSheafTerminal_isTerminal S).mono_from _
  χ₀ := huSheafToTerminal
  χ := characteristicMap
  isPullback := characteristic_isPullback
  uniq f _ χ₀' χ' H := by
    have e : χ₀' = huSheafToTerminal _ :=
      (huSheafTerminal_isTerminal S).hom_ext _ _
    subst χ₀'
    exact characteristic_unique_map f χ' H

instance huSheaf_hasSubobjectClassifier (S : HUSite m) :
    HasSubobjectClassifier (HUSheaf S) := ⟨⟨huSheafClassifier S⟩⟩

end MLEST.HUInfinity.Sheafification
