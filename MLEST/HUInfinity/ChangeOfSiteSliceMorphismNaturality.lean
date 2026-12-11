import MLEST.HUInfinity.ChangeOfSiteSliceMorphismFiber

/-!
# Stage 13C: naturality of the two reconstruction comparisons

These equations are literal equalities of represented natural-map labels.
They do not rely on identifying arbitrary external families with HU sets.
The proposed code has not been kernel compiled.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- The unit H → Σ_F Fib(η) is natural in represented slice maps
    f : (H,η) → (K,θ). -/
theorem reconstructedForward_slice_natural (S : HUSite m)
    {F H K : HUPresheaf S}
    (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    (hover : f ≫ θ = η) :
    reconstructedForward S η ≫
      totalMorphism S F (fiberMorphism S η θ f hover) =
    f ≫ reconstructedForward S θ := by
  apply hu_hom_ext
  intro c y z
  rw [hu_comp_read (reconstructedForward S η) (totalMorphism S F (fiberMorphism S η θ f hover)) c y z]
  simp only [hu_comp_read, reconstructedForward_read, totalMorphism_read]
  constructor
  · rintro ⟨w, ⟨x, hη, hpw⟩,
      ⟨_, x₀, y₀, v, o, hpw₀, hpz, hpo, hfib⟩⟩
    have hx : x = x₀ := (pair_coordinates hpw hpw₀).1
    have hy : y = y₀ := (pair_coordinates hpw hpw₀).2
    subst x₀
    subst y₀
    have hfib' : FiberMorphismRel S η θ f o y v :=
      (fiberMorphism_read S η θ f hover o y v).mp hfib
    rcases hfib' with ⟨hSource, c₀, x₁, hpo₀, hf⟩
    have hc : c₀ = c := (pair_coordinates hpo₀ hpo).1
    have hx₁ : x₁ = x := (pair_coordinates hpo₀ hpo).2
    subst c₀
    subst x₁
    have hfibTarget : SliceFiberRel S θ o v :=
      (fiber_morphism_typed S η θ f hover ⟨hSource, c, x, hpo₀, hf⟩).2
    obtain ⟨c', x', hpo', hKv, hθ⟩ := hfibTarget
    have hcc' : c' = c := (pair_coordinates hpo' hpo).1
    have hxx' : x' = x := (pair_coordinates hpo' hpo).2
    subst c'
    subst x'
    exact ⟨v, hf, x, hθ, hpz⟩
  · rintro ⟨v, hf, x, hθ, hpz⟩
    have hη : Ter m 2 η.val c y x := by
      have hcomp : Ter m 2 (f ≫ θ).val c y x :=
        (hu_comp_read f θ c y x).mpr ⟨v, hf, hθ⟩
      rw [hover] at hcomp
      exact hcomp
    obtain ⟨w, hpw⟩ := exists_pair S.theory.1.2.1 x y
    obtain ⟨o, hpo⟩ := exists_pair S.theory.1.2.1 c x
    have hHy : (H.code.read m).fib c y :=
      (η.property.law.typed c y x hη).1
    have hFx : (F.code.read m).fib c x :=
      (η.property.law.typed c y x hη).2
    have hGfiber : SliceFiberRel S η o y :=
      ⟨c, x, hpo, hHy, hη⟩
    have hGtotal : SliceTotalFiberRel S F (sliceFiberPresheaf S η) c w := by
      refine ⟨x, y, o, hpw, hpo, hFx, ?_⟩
      rw [sliceFiberPresheaf_read S η]
      exact hGfiber
    have hFiberMap : FiberMorphismRel S η θ f o y v :=
      ⟨hGfiber, c, x, hpo, hf⟩
    have hTotalMap :
        TotalMorphismRel S F (fiberMorphism S η θ f hover) c w z :=
      ⟨hGtotal, x, y, v, o, hpw, hpz, hpo,
        (fiberMorphism_read S η θ f hover o y v).mpr hFiberMap⟩
    exact ⟨w, ⟨x, hη, hpw⟩,
      hTotalMap⟩

/-- Naturality of the unit G → Fib(Σ_F G → F) in a represented map
    α : G → K on the actual element site. -/
theorem secondTag_natural (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K) :
    secondTag S F G ≫
      fiberMorphism S (sliceTotalProjection S F G)
        (sliceTotalProjection S F K) (totalMorphism S F α)
        (totalMorphism_over S F α) =
      α ≫ secondTag S F K := by
  apply hu_hom_ext
  intro o y z
  rw [hu_comp_read (secondTag S F G) (fiberMorphism S (sliceTotalProjection S F G)
    (sliceTotalProjection S F K) (totalMorphism S F α) (totalMorphism_over S F α)) o y z]
  simp only [hu_comp_read, secondTag_read, fiberMorphism_read]
  constructor
  · rintro ⟨w, ⟨c, x, hpo, hpw, hFx, hGy⟩,
      ⟨_, c₀, x₀, hpo₀, hT⟩⟩
    have hc : c₀ = c := (pair_coordinates hpo₀ hpo).1
    have hx : x₀ = x := (pair_coordinates hpo₀ hpo).2
    subst c₀
    subst x₀
    have hT' : TotalMorphismRel S F α c w z :=
      (totalMorphism_read S F α c w z).mp hT
    obtain ⟨_, x', y', v, o', hpw', hpz, hpo', hα⟩ := hT'
    have hxx : x' = x := (pair_coordinates hpw' hpw).1
    have hyy : y' = y := (pair_coordinates hpw' hpw).2
    subst x'
    subst y'
    have hoo : o' = o := pair_code_unique S.theory.1.1.ext1 hpo' hpo
    subst o'
    have hKv : (K.code.read m).fib o v :=
      (α.property.law.typed o y v hα).2
    exact ⟨v, hα, ⟨c, x, hpo, hpz, hFx, hKv⟩⟩
  · rintro ⟨v, hα, ⟨c, x, hpo, hpz, hFx, hKv⟩⟩
    have hGy : (G.code.read m).fib o y :=
      (α.property.law.typed o y v hα).1
    obtain ⟨w, hpw⟩ := exists_pair S.theory.1.2.1 x y
    have hSrc : SliceTotalFiberRel S F G c w :=
      ⟨x, y, o, hpw, hpo, hFx, hGy⟩
    have hProjection :
        Ter m 2 (sliceTotalProjection S F G).val c w x :=
      (sliceTotalProjection_read S F G c w x).mpr ⟨hSrc, y, hpw⟩
    have hFiberSrc : SliceFiberRel S (sliceTotalProjection S F G) o w :=
      ⟨c, x, hpo, by
        rw [sliceTotalPresheaf_read S F G]
        exact hSrc, hProjection⟩
    have hTotalMap : TotalMorphismRel S F α c w z :=
      ⟨hSrc, x, y, v, o, hpw, hpz, hpo, hα⟩
    have hFiberMap :
        FiberMorphismRel S (sliceTotalProjection S F G)
          (sliceTotalProjection S F K) (totalMorphism S F α) o w z :=
      ⟨hFiberSrc, c, x, hpo,
        (totalMorphism_read S F α c w z).mpr hTotalMap⟩
    exact ⟨w, ⟨c, x, hpo, hpw, hFx, hGy⟩,
      hFiberMap⟩

end MLEST.HUInfinity.ChangeOfSite
