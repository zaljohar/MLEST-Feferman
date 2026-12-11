import MLEST.HUInfinity.ChangeOfSiteSliceMorphismTotal

/-!
# Stage 13B: fiber restriction on *represented* slice morphisms

For maps η : H ⟶ F, θ : K ⟶ F and f : H ⟶ K satisfying
f ≫ θ = η, construct the fiberwise natural map Fib(η) ⟶ Fib(θ).
No external category of all fibers, or unbounded Replacement, is used.

Uncompiled source candidate: Lean kernel acceptance is not yet established.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- Apply f within the fixed η-fiber above the primitive pair `o = (c,x)`.
    The commutation equation f ≫ θ = η is used in the proofs, not built
    into the relation being comprehended. -/
def FiberMorphismRel (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    (o y z : A) : Prop :=
  SliceFiberRel S η o y ∧
    ∃ c x, Pair1 m c x o ∧ Ter m 2 f.val c y z

/-- The commuting triangle ensures the output of f remains in the
    θ-fiber over the very same represented element object o. -/
theorem fiber_morphism_typed (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    (hover : f ≫ θ = η)
    {o y z : A} (h : FiberMorphismRel S η θ f o y z) :
    SliceFiberRel S η o y ∧ SliceFiberRel S θ o z := by
  obtain ⟨hsrc, c, x, hpo, hf⟩ := h
  obtain ⟨c₀, x₀, hpo₀, hHy, hη⟩ := hsrc
  have hc : c₀ = c := (pair_coordinates hpo₀ hpo).1
  have hx : x₀ = x := (pair_coordinates hpo₀ hpo).2
  subst c₀
  subst x₀
  have hKz : (K.code.read m).fib c z := (f.property.law.typed c y z hf).2
  obtain ⟨x', hθ, _⟩ := θ.property.law.total c z hKz
  have hcomp : Ter m 2 (f ≫ θ).val c y x' :=
    (hu_comp_read f θ c y x').mpr ⟨z, hf, hθ⟩
  rw [hover] at hcomp
  have heq : x' = x := nat_unique η.property.law hcomp hη
  subst x'
  exact ⟨⟨c, x, hpo₀, hHy, hη⟩, ⟨c, x, hpo, hKz, hθ⟩⟩

/-- The restriction of f to an η-fiber has a value on every section. -/
theorem fiber_morphism_exists (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    {o y : A} (hy : SliceFiberRel S η o y) :
    ∃ z, FiberMorphismRel S η θ f o y z := by
  obtain ⟨c, x, hpo, hHy, hη⟩ := hy
  obtain ⟨z, hf, _⟩ := f.property.law.total c y hHy
  exact ⟨z, ⟨c, x, hpo, hHy, hη⟩, c, x, hpo, hf⟩

/-- Uniqueness reduces to functionality of f, since each element object
    fixes the base index of its fiber. -/
theorem fiber_morphism_unique (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    {o y z z' : A}
    (h : FiberMorphismRel S η θ f o y z)
    (h' : FiberMorphismRel S η θ f o y z') : z = z' := by
  obtain ⟨_, c, x, hpo, hf⟩ := h
  obtain ⟨_, c', x', hpo', hf'⟩ := h'
  have hc : c = c' := (pair_coordinates hpo hpo').1
  subst c'
  exact nat_unique f.property.law hf hf'

/-- Naturality of the fiberwise map along the unique lift of a base arrow.
    No choice of external sections is involved. -/
theorem fiber_morphism_restrict (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    {od oc a y y' z z' : A}
    (ha : Hom m (categoryOfElementsSite S F).cat od oc a)
    (hH : ((sliceFiberPresheaf S η).code.read m).act a y y')
    (hmap : FiberMorphismRel S η θ f oc y z)
    (hK : ((sliceFiberPresheaf S θ).code.read m).act a z z') :
    FiberMorphismRel S η θ f od y' z' := by
  have hH' : SliceFiberActionRel S η a y y' := by
    rw [sliceFiberPresheaf_read S η] at hH
    exact hH
  have hK' : SliceFiberActionRel S θ a z z' := by
    rw [sliceFiberPresheaf_read S θ] at hK
    exact hK
  obtain ⟨u, x, c, hpa, ht, hη, hHa⟩ := hH'
  obtain ⟨v, t, c', hpb, ht', hθ, hKa⟩ := hK'
  have huv : u = v := (pair_coordinates hpa hpb).1
  have hxt : x = t := (pair_coordinates hpa hpb).2
  subst v
  subst t
  have hcc' : c = c' := graph_functional S.laws.2.1 ht ht'
  subst c'
  obtain ⟨_, c₀, x₀, hpo, hf⟩ := hmap
  have haE : Hom m (canonicalElementSiteLabels S F).graph.fields od oc a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od oc a at ha
    exact ha
  obtain ⟨d, c₁, v, x₁, t₁, hpaE, hpod, hpoc, hbase, hFact⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph haE
  have hv : v = u := (pair_coordinates hpaE hpa).1
  have hx : x₁ = x := (pair_coordinates hpaE hpa).2
  subst v
  subst x₁
  have hc₁ : c₁ = c := graph_functional S.laws.2.1 hbase.2 ht
  subst c₁
  have hco : c₀ = c := (pair_coordinates hpo hpoc).1
  subst c₀
  have hNat : Ter m 2 f.val d y' z' :=
    f.property.law.natural d c u y y' z z' hbase hHa hf hKa
  have hsrc : SliceFiberRel S η od y' := by
    have hcy : ((sliceFiberPresheaf S η).code.read m).fib od y' :=
      (act_output (categoryOfElementsSite S F).laws
        (sliceFiberPresheaf S η).valid.law ha hH).2
    rw [sliceFiberPresheaf_read S η] at hcy
    exact hcy
  exact ⟨hsrc, d, t₁, hpod, hNat⟩

/-- A represented natural transformation of the presheaves on the
    actual category of elements. -/
theorem fiber_morphism_law (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    (hover : f ≫ θ = η) :
    NatLaw m (categoryOfElementsSite S F).cat
      ((sliceFiberPresheaf S η).code.read m)
      ((sliceFiberPresheaf S θ).code.read m) (FiberMorphismRel S η θ f) := by
  constructor
  · intro o y z h
    have ht := fiber_morphism_typed S η θ f hover h
    rw [sliceFiberPresheaf_read S η, sliceFiberPresheaf_read S θ]
    exact ht
  · intro o y hy
    have hy' : SliceFiberRel S η o y := by
      rw [sliceFiberPresheaf_read S η] at hy
      exact hy
    obtain ⟨z, hz⟩ := fiber_morphism_exists S η θ f hy'
    exact ⟨z, hz, fun z' hz' => fiber_morphism_unique S η θ f hz' hz⟩
  · intro od oc a y y' z z' ha hH hf hK
    exact fiber_morphism_restrict S η θ f ha hH hf hK

/-- The comprehension only mentions existing, fixed labels η, θ and f. -/
theorem fiber_morphism_rep (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K) :
    NRep m 2 (FiberMorphismRel S η θ f) := by
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ o y z,
      Triple1 m o y z t ∧ FiberMorphismRel S η θ f o y z)
    (by dsimp [FiberMorphismRel, SliceFiberRel]; fo_fixed)
  exact ⟨n, hn⟩

/-- A genuine grade-two coded morphism between the represented fiber
    presheaves. -/
noncomputable def fiberMorphism (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    (hover : f ≫ θ = η) :
    sliceFiberPresheaf S η ⟶ sliceFiberPresheaf S θ :=
  huHomOfRelation (FiberMorphismRel S η θ f)
    (fiber_morphism_law S η θ f hover) (fiber_morphism_rep S η θ f)

theorem fiberMorphism_read (S : HUSite m)
    {F H K : HUPresheaf S} (η : H ⟶ F) (θ : K ⟶ F) (f : H ⟶ K)
    (hover : f ≫ θ = η) (o y z : A) :
    Ter m 2 (fiberMorphism S η θ f hover).val o y z ↔
      FiberMorphismRel S η θ f o y z :=
  huHomOfRelation_read (FiberMorphismRel S η θ f)
    (fiber_morphism_law S η θ f hover) (fiber_morphism_rep S η θ f) o y z

/-- Identities are preserved strictly (at the literal graph-label level). -/
theorem fiberMorphism_id (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    fiberMorphism S η η (𝟙 H) (by simp) = 𝟙 (sliceFiberPresheaf S η) := by
  apply hu_hom_ext
  intro o y z
  rw [fiberMorphism_read, hu_id_read, sliceFiberPresheaf_read S η]
  constructor
  · rintro ⟨hsrc, c, x, hpo, hid⟩
    have hyz : z = y := ((hu_id_read H c y z).mp hid).2
    exact ⟨hsrc, hyz⟩
  · rintro ⟨hsrc, rfl⟩
    obtain ⟨c, x, hpo, hHy, hη⟩ := hsrc
    exact ⟨⟨c, x, hpo, hHy, hη⟩, c, x, hpo,
      (hu_id_read H c z z).mpr ⟨hHy, rfl⟩⟩

/-- Slice-map composition is preserved by the represented fiber map.
    Its proof uses the intermediate θ-fiber, not an unrestricted object
    of all fibers. -/
theorem fiberMorphism_comp (S : HUSite m)
    {F H K L : HUPresheaf S}
    (η : H ⟶ F) (θ : K ⟶ F) (τ : L ⟶ F)
    (f : H ⟶ K) (g : K ⟶ L)
    (hfg : f ≫ θ = η) (hgt : g ≫ τ = θ) :
    fiberMorphism S η τ (f ≫ g) (by
      calc
        (f ≫ g) ≫ τ = f ≫ (g ≫ τ) := Category.assoc f g τ
        _ = f ≫ θ := by rw [hgt]
        _ = η := hfg) =
      fiberMorphism S η θ f hfg ≫ fiberMorphism S θ τ g hgt := by
  apply hu_hom_ext
  intro o y z
  simp only [fiberMorphism_read, hu_comp_read]
  constructor
  · rintro ⟨hsrc, c, x, hpo, hfgz⟩
    obtain ⟨v, hf, hg⟩ := (hu_comp_read f g c y z).mp hfgz
    have hmap : FiberMorphismRel S η θ f o y v :=
      ⟨hsrc, c, x, hpo, hf⟩
    have hmid : SliceFiberRel S θ o v :=
      (fiber_morphism_typed S η θ f hfg hmap).2
    exact ⟨v, hmap, ⟨hmid, c, x, hpo, hg⟩⟩
  · rintro ⟨v, ⟨hsrc, c, x, hpo, hf⟩,
      ⟨_, c', x', hpo', hg⟩⟩
    have hc : c = c' := (pair_coordinates hpo hpo').1
    subst c'
    exact ⟨hsrc, c, x, hpo,
      (hu_comp_read f g c y z).mpr ⟨v, hf, hg⟩⟩

end MLEST.HUInfinity.ChangeOfSite
