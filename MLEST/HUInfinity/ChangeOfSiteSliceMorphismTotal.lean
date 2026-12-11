import MLEST.HUInfinity.ChangeOfSiteSliceSecondReconstruction

/-!
# Stage 13A: dependent sum on *represented* morphisms

For a represented natural transformation α : G ⟶ K on the represented
category of elements of F, we construct a represented natural map
Σ_F α : Σ_F G ⟶ Σ_F K.  All graph labels are at membership grade two.

The source is a Lean proof candidate. It is not a claim of kernel verification.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- Preserve the first tag and apply α to the payload in the fiber over
    the primitive object code `o = ⟨c,x⟩₁`. -/
def TotalMorphismRel (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K)
    (c z w : A) : Prop :=
  SliceTotalFiberRel S F G c z ∧
    ∃ x y y' o, Pair1 m x y z ∧ Pair1 m x y' w ∧
      Pair1 m c x o ∧ Ter m 2 α.val o y y'

/-- Typedness of the totalized graph, without replacing the HU codes by
    external functions. -/
theorem total_morphism_typed (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K)
    {c z w : A} (h : TotalMorphismRel S F α c z w) :
    SliceTotalFiberRel S F G c z ∧ SliceTotalFiberRel S F K c w := by
  obtain ⟨hG, x, y, y', o, hz, hw, hpo, hα⟩ := h
  obtain ⟨x₀, y₀, o₀, hz₀, hpo₀, hFx, hGy⟩ := hG
  have hx : x₀ = x := (pair_coordinates hz₀ hz).1
  have hy : y₀ = y := (pair_coordinates hz₀ hz).2
  subst x₀
  subst y₀
  have ho : o₀ = o := pair_code_unique S.theory.1.1.ext1 hpo₀ hpo
  subst o₀
  have hKy : (K.code.read m).fib o y' := (α.property.law.typed o y y' hα).2
  exact ⟨⟨x, y, o, hz₀, hpo₀, hFx, hGy⟩, ⟨x, y', o, hw, hpo, hFx, hKy⟩⟩

/-- Totality follows from totality of α and existence of the first
    membership primitive pair. -/
theorem total_morphism_exists (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K)
    {c z : A} (hz : SliceTotalFiberRel S F G c z) :
    ∃ w, TotalMorphismRel S F α c z w := by
  obtain ⟨x, y, o, hpz, hpo, hFx, hGy⟩ := hz
  obtain ⟨y', hα, _⟩ := α.property.law.total o y hGy
  obtain ⟨w, hpw⟩ := exists_pair S.theory.1.2.1 x y'
  exact ⟨w, ⟨x, y, o, hpz, hpo, hFx, hGy⟩,
    x, y, y', o, hpz, hpw, hpo, hα⟩

/-- Determinacy of the tagged map relies on *both* coordinate uniqueness
    and single-valuedness of the original represented transformation. -/
theorem total_morphism_unique (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K)
    {c z w w' : A}
    (h : TotalMorphismRel S F α c z w)
    (h' : TotalMorphismRel S F α c z w') : w = w' := by
  obtain ⟨_, x, y, v, o, hpz, hpw, hpo, hα⟩ := h
  obtain ⟨_, x', y', v', o', hpz', hpw', hpo', hα'⟩ := h'
  have hx : x = x' := (pair_coordinates hpz hpz').1
  have hy : y = y' := (pair_coordinates hpz hpz').2
  subst x'
  subst y'
  have ho : o = o' := pair_code_unique S.theory.1.1.ext1 hpo hpo'
  subst o'
  have hv : v = v' := nat_unique α.property.law hα hα'
  subst v'
  exact pair_code_unique S.theory.1.1.ext1 hpw hpw'

/-- Naturality of the totalized map.  Arrow a = (u,x) upstairs is the
    unique lift of u with the prescribed codomain section x. -/
theorem total_morphism_restrict (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K)
    {c d u z z' w w' : A}
    (hu : Hom m S.cat c d u)
    (hG : ((sliceTotalPresheaf S F G).code.read m).act u z z')
    (hα : TotalMorphismRel S F α d z w)
    (hK : ((sliceTotalPresheaf S F K).code.read m).act u w w') :
    TotalMorphismRel S F α c z' w' := by
  have hG' : SliceTotalActionRel S F G u z z' := by
    rw [sliceTotalPresheaf_read S F G] at hG
    exact hG
  have hK' : SliceTotalActionRel S F K u w w' := by
    rw [sliceTotalPresheaf_read S F K] at hK
    exact hK
  obtain ⟨x, y, x₁, y₁, a, hpz, hpz', hpa, hF, hGa⟩ := hG'
  obtain ⟨v, t, v₁, t₁, b, hpw, hpw', hpb, hF', hKb⟩ := hK'
  obtain ⟨_, x₀, y₀, t₀, o, hpz₀, hpw₀, hpo, hα₀⟩ := hα
  have hxx₀ : x = x₀ := (pair_coordinates hpz hpz₀).1
  have hyy₀ : y = y₀ := (pair_coordinates hpz hpz₀).2
  subst x₀
  subst y₀
  have hvx : v = x := (pair_coordinates hpw hpw₀).1
  have htt : t = t₀ := (pair_coordinates hpw hpw₀).2
  subst v
  subst t
  have hab : a = b := pair_code_unique S.theory.1.1.ext1 hpa hpb
  subst b
  have hx₁ : x₁ = v₁ := act_unique F.valid.law hF hF'
  subst v₁
  obtain ⟨od, oc, he, _hy, _hy'⟩ := G.valid.law.typedAct a y y₁ hGa
  have he' : Hom m (canonicalElementSiteLabels S F).graph.fields od oc a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od oc a at he
    exact he
  obtain ⟨e, d₀, u₀, x₀, x', hpa₀, hpod, hpoc, hbase, hFact⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph he'
  have hu₀ : u₀ = u := (pair_coordinates hpa₀ hpa).1
  have hx₀ : x₀ = x := (pair_coordinates hpa₀ hpa).2
  subst u₀
  subst x₀
  have hdd₀ : d₀ = d := graph_functional S.laws.2.1 hbase.2 hu.2
  subst d₀
  have hec : e = c := graph_functional S.laws.1 hbase.1 hu.1
  subst e
  have hx' : x' = x₁ := act_unique F.valid.law hFact hF
  subst x'
  have hoo : oc = o := pair_code_unique S.theory.1.1.ext1 hpoc hpo
  subst oc
  have hTagNat : Ter m 2 α.val od y₁ t₁ :=
    α.property.law.natural od o a y y₁ t₀ t₁ he hGa hα₀ hKb
  have hsrc : SliceTotalFiberRel S F G c z' := by
    have hz' : ((sliceTotalPresheaf S F G).code.read m).fib c z' :=
      (act_output S.laws (sliceTotalPresheaf S F G).valid.law hu hG).2
    rw [sliceTotalPresheaf_read S F G] at hz'
    exact hz'
  exact ⟨hsrc, x₁, y₁, t₁, od, hpz', hpw', hpod, hTagNat⟩

/-- This is a natural transformation on the base represented presheaves. -/
theorem total_morphism_law (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K) :
    NatLaw m S.cat ((sliceTotalPresheaf S F G).code.read m)
      ((sliceTotalPresheaf S F K).code.read m) (TotalMorphismRel S F α) := by
  constructor
  · intro c z w h
    have ht := total_morphism_typed S F α h
    rw [sliceTotalPresheaf_read S F G, sliceTotalPresheaf_read S F K]
    exact ht
  · intro c z hz
    have hz' : SliceTotalFiberRel S F G c z := by
      rw [sliceTotalPresheaf_read S F G] at hz
      exact hz
    obtain ⟨w, hw⟩ := total_morphism_exists S F α hz'
    exact ⟨w, hw, fun w' hw' => total_morphism_unique S F α hw' hw⟩
  · intro c d u z z' w w' hu hG hα hK
    exact total_morphism_restrict S F α hu hG hα hK

/-- Fixed-container comprehension creates a literal grade-two graph
    for the totalized natural transformation. -/
theorem total_morphism_rep (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K) :
    NRep m 2 (TotalMorphismRel S F α) := by
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ c z w,
      Triple1 m c z w t ∧ TotalMorphismRel S F α c z w)
    (by dsimp [TotalMorphismRel, SliceTotalFiberRel]; fo_fixed)
  exact ⟨n, hn⟩

/-- Actual morphism in the category of grade-two HU-coded presheaves. -/
noncomputable def totalMorphism (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K) :
    sliceTotalPresheaf S F G ⟶ sliceTotalPresheaf S F K :=
  huHomOfRelation (TotalMorphismRel S F α)
    (total_morphism_law S F α) (total_morphism_rep S F α)

theorem totalMorphism_read (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K)
    (c z w : A) :
    Ter m 2 (totalMorphism S F α).val c z w ↔
      TotalMorphismRel S F α c z w :=
  huHomOfRelation_read (TotalMorphismRel S F α)
    (total_morphism_law S F α) (total_morphism_rep S F α) c z w

/-- Naturality of the dependent-sum projection in the family morphism. -/
theorem totalMorphism_over (S : HUSite m) (F : HUPresheaf S)
    {G K : HUPresheaf (categoryOfElementsSite S F)} (α : G ⟶ K) :
    totalMorphism S F α ≫ sliceTotalProjection S F K =
      sliceTotalProjection S F G := by
  apply hu_hom_ext
  intro c z x
  simp only [hu_comp_read, totalMorphism_read, sliceTotalProjection_read]
  constructor
  · rintro ⟨w, ⟨hG, t, y, y', o, hz, hw, hpo, hα⟩, ⟨_, v, hw'⟩⟩
    have hx : t = x := (pair_coordinates hw hw').1
    exact ⟨hG, y, hx ▸ hz⟩
  · rintro ⟨hG, y, hz⟩
    obtain ⟨w, hw⟩ := total_morphism_exists S F α hG
    obtain ⟨t, z₀, z₁, o, hz₀, hw₀, _, _⟩ := hw.2
    have ht : t = x := (pair_coordinates hz₀ hz).1
    subst t
    exact ⟨w, hw, ⟨(total_morphism_typed S F α hw).2, z₁, hw₀⟩⟩

/-- Identity is respected literally as equality of represented graph
    labels, not simply as an external pointwise isomorphism. -/
theorem totalMorphism_id (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    totalMorphism S F (𝟙 G) = 𝟙 (sliceTotalPresheaf S F G) := by
  apply hu_hom_ext
  intro c z w
  rw [totalMorphism_read, hu_id_read, sliceTotalPresheaf_read S F G]
  constructor
  · rintro ⟨hz, x, y, y', o, hpz, hpw, hpo, hα⟩
    have hyy' : y' = y := ((hu_id_read G o y y').mp hα).2
    subst y'
    have hzw : z = w := pair_code_unique S.theory.1.1.ext1 hpz hpw
    exact ⟨hz, hzw.symm⟩
  · rintro ⟨hz, rfl⟩
    obtain ⟨x, y, o, hpz, hpo, hFx, hGy⟩ := hz
    refine ⟨⟨x, y, o, hpz, hpo, hFx, hGy⟩, x, y, y, o,
      hpz, hpz, hpo, ?_⟩
    exact (hu_id_read G o y y).mpr ⟨hGy, rfl⟩

/-- Composition of represented morphisms is preserved. -/
theorem totalMorphism_comp (S : HUSite m) (F : HUPresheaf S)
    {G K L : HUPresheaf (categoryOfElementsSite S F)}
    (α : G ⟶ K) (β : K ⟶ L) :
    totalMorphism S F (α ≫ β) =
      totalMorphism S F α ≫ totalMorphism S F β := by
  apply hu_hom_ext
  intro c z w
  simp only [totalMorphism_read, hu_comp_read]
  constructor
  · rintro ⟨hG, x, y, y', o, hpz, hpw, hpo, hαβ⟩
    obtain ⟨v, hα, hβ⟩ := (hu_comp_read α β o y y').mp hαβ
    obtain ⟨mid, hpMid⟩ := exists_pair S.theory.1.2.1 x v
    have hK : SliceTotalFiberRel S F K c mid := by
      obtain ⟨x₀, y₀, o₀, hpz₀, hpo₀, hx, hy⟩ := hG
      have hxx : x₀ = x := (pair_coordinates hpz₀ hpz).1
      have hyy : y₀ = y := (pair_coordinates hpz₀ hpz).2
      subst x₀
      subst y₀
      have hoo : o₀ = o := pair_code_unique S.theory.1.1.ext1 hpo₀ hpo
      subst o₀
      exact ⟨x, v, o, hpMid, hpo, hx, (α.property.law.typed o y v hα).2⟩
    exact ⟨mid, ⟨hG, x, y, v, o, hpz, hpMid, hpo, hα⟩,
      ⟨hK, x, v, y', o, hpMid, hpw, hpo, hβ⟩⟩
  · rintro ⟨mid, ⟨hG, x, y, v, o, hpz, hpMid, hpo, hα⟩,
      ⟨_, x', v', y', o', hpMid', hpw, hpo', hβ⟩⟩
    have hxx : x = x' := (pair_coordinates hpMid hpMid').1
    have hvv : v = v' := (pair_coordinates hpMid hpMid').2
    subst x'
    subst v'
    have hoo : o = o' := pair_code_unique S.theory.1.1.ext1 hpo hpo'
    subst o'
    exact ⟨hG, x, y, y', o, hpz, hpw, hpo,
      (hu_comp_read α β o y y').mpr ⟨v, hα, hβ⟩⟩

end MLEST.HUInfinity.ChangeOfSite
