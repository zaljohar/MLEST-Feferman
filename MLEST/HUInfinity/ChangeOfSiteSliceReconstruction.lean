import MLEST.HUInfinity.ChangeOfSiteSliceFiberPresheaf
import MLEST.HUInfinity.SheafFiber

/-!
# Stage 11: reconstruction of a represented slice object

Given η : H ⟶ F, Stage 10 represents the fiber presheaf `Fib η` on
`∫ F`, and Stage 9 represents its dependent sum `Σ_F (Fib η)` over F.
This module constructs two grade-two natural-map graphs

  H  ---->  Σ_F (Fib η) ,    y ↦ (η(y), y)
  Σ_F (Fib η) ----> H ,     (x,y) ↦ y,

and proves, as Lean SOURCE CANDIDATES, that they are inverse morphisms.
The central equivalence is a relation on literal primitive ordered pairs.
No external function is silently substituted for an HU graph label.

This source has NOT BEEN KERNEL COMPILED. Its conclusions are conditional
on successful elaboration of Stage 7--10 and of this module. It does not
establish the second reconstruction Σ_F (Fib (Σ_F G→F)) ≅ G, nor the
represented sheaf-preservation theorem.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- The candidate reconstructed domain of a slice map η : H → F. -/
noncomputable def reconstructedSlice (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) : HUPresheaf S :=
  sliceTotalPresheaf S F (sliceFiberPresheaf S η)

/-- The grade-two relation sending y to the literal pair (η_c(y),y). -/
def ReconstructForwardRel (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F)
    (c y z : A) : Prop :=
  ∃ x, Ter m 2 η.val c y x ∧ Pair1 m x y z

/-- The inverse graph, with the same primitive pair witness. -/
def ReconstructBackwardRel (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F)
    (c z y : A) : Prop :=
  ReconstructForwardRel S η c y z

/-- Exact analysis of all sections of the reconstructed presheaf. -/
theorem reconstructed_fiber_iff (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) (c z : A) :
    ((reconstructedSlice S η).code.read m).fib c z ↔
      ∃ y x, (H.code.read m).fib c y ∧
        Ter m 2 η.val c y x ∧ Pair1 m x y z := by
  change ((sliceTotalPresheaf S F (sliceFiberPresheaf S η)).code.read m).fib c z ↔ _
  rw [sliceTotalPresheaf_read S F (sliceFiberPresheaf S η)]
  change SliceTotalFiberRel S F (sliceFiberPresheaf S η) c z ↔ _
  constructor
  · rintro ⟨x, y, o, hpz, hpo, _hFx, hGy⟩
    rw [sliceFiberPresheaf_read S η] at hGy
    change SliceFiberRel S η o y at hGy
    obtain ⟨c', x', hpo', hHy, hη⟩ := hGy
    obtain ⟨hc, hx⟩ := pair_coordinates hpo hpo'
    subst c'
    subst x'
    exact ⟨y, x, hHy, hη, hpz⟩
  · rintro ⟨y, x, hHy, hη, hpz⟩
    obtain ⟨o, hpo⟩ := exists_pair S.theory.1.2.1 c x
    have hFx : (F.code.read m).fib c x :=
      (η.property.law.typed c y x hη).2
    have hGy : ((sliceFiberPresheaf S η).code.read m).fib o y := by
      rw [sliceFiberPresheaf_read S η]
      exact ⟨c, x, hpo, hHy, hη⟩
    exact ⟨x, y, o, hpz, hpo, hFx, hGy⟩

/-- The already constructed dependent-sum action is the corresponding
exact relation for `reconstructedSlice`. -/
theorem reconstructed_action_iff (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) (u z z' : A) :
    ((reconstructedSlice S η).code.read m).act u z z' ↔
      SliceTotalActionRel S F (sliceFiberPresheaf S η) u z z' := by
  change ((sliceTotalPresheaf S F (sliceFiberPresheaf S η)).code.read m).act u z z' ↔ _
  rw [sliceTotalPresheaf_read S F (sliceFiberPresheaf S η)]
  rfl

/-- Naturality of the canonical tag map is proved by untagging an action
in Σ_F Fib η and using functionality of the action on H. -/
theorem reconstruct_restrict (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F)
    {c d u y y' z z' : A}
    (hu : Hom m S.cat c d u)
    (hH : (H.code.read m).act u y y')
    (hfor : ReconstructForwardRel S η d y z)
    (hK : ((reconstructedSlice S η).code.read m).act u z z') :
    ReconstructForwardRel S η c y' z' := by
  obtain ⟨x, hη, hpz⟩ := hfor
  have hK' : SliceTotalActionRel S F (sliceFiberPresheaf S η) u z z' :=
    (reconstructed_action_iff S η u z z').mp hK
  obtain ⟨x₀, y₀, x₁, y₁, a, hpz₀, hpz₁, hpa, hFact, hGact⟩ := hK'
  obtain ⟨hx, hy⟩ := pair_coordinates hpz₀ hpz
  subst x₀
  subst y₀
  rw [sliceFiberPresheaf_read S η] at hGact
  change SliceFiberActionRel S η a y y₁ at hGact
  obtain ⟨u₀, x₀, d₀, hpa₀, _ht, _hη₀, hHact₀⟩ := hGact
  have hu₀ : u₀ = u := (pair_coordinates hpa₀ hpa).1
  subst u₀
  have heq : y₁ = y' := act_unique H.valid.law hHact₀ hH
  subst y₁
  have hη' : Ter m 2 η.val c y' x₁ :=
    η.property.law.natural c d u y y' x x₁ hu hH hη hFact
  exact ⟨x₁, hη', hpz₁⟩

/-- A literal graph definition of the tag map is a represented natural
transformation in the original grade-two framework. -/
theorem reconstruct_forward_law (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    NatLaw m S.cat (H.code.read m)
      ((reconstructedSlice S η).code.read m)
      (ReconstructForwardRel S η) := by
  constructor
  · rintro c y z ⟨x, hη, hpz⟩
    exact ⟨(η.property.law.typed c y x hη).1,
      (reconstructed_fiber_iff S η c z).mpr
        ⟨y, x, (η.property.law.typed c y x hη).1, hη, hpz⟩⟩
  · intro c y hy
    obtain ⟨x, hη, _⟩ := η.property.law.total c y hy
    obtain ⟨z, hpz⟩ := exists_pair S.theory.1.2.1 x y
    refine ⟨z, ⟨x, hη, hpz⟩, ?_⟩
    intro z' h'
    obtain ⟨x', hη', hpz'⟩ := h'
    have heq : x' = x := nat_unique η.property.law hη' hη
    subst x'
    exact pair_code_unique S.theory.1.1.ext1 hpz' hpz
  · intro c d u y y' z z' hu hH hfor hK
    exact reconstruct_restrict S η hu hH hfor hK

/-- Reversing the graph is natural because the same tagged restriction
contains exactly the H-restriction of the untagged payload. -/
theorem reconstruct_backward_law (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    NatLaw m S.cat ((reconstructedSlice S η).code.read m)
      (H.code.read m) (ReconstructBackwardRel S η) := by
  constructor
  · rintro c z y ⟨x, hη, hpz⟩
    exact ⟨(reconstructed_fiber_iff S η c z).mpr
      ⟨y, x, (η.property.law.typed c y x hη).1, hη, hpz⟩,
      (η.property.law.typed c y x hη).1⟩
  · intro c z hz
    obtain ⟨y, x, _hy, hη, hpz⟩ :=
      (reconstructed_fiber_iff S η c z).mp hz
    refine ⟨y, ⟨x, hη, hpz⟩, ?_⟩
    intro y' h'
    obtain ⟨x', hη', hpz'⟩ := h'
    exact (pair_coordinates hpz hpz').2.symm
  · intro c d u z z' y y' hu hK hback hH
    exact reconstruct_restrict S η hu hH hback hK

/-- No external graph is substituted for an internal map: the exact
ternary label is obtained via the same fixed comprehension axiom used
throughout the MLEST code. -/
theorem reconstruct_forward_rep (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    NRep m 2 (ReconstructForwardRel S η) := by
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ c y z,
      Triple1 m c y z t ∧ ReconstructForwardRel S η c y z)
    (by dsimp [ReconstructForwardRel]; fo_fixed)
  exact ⟨n, hn⟩

theorem reconstruct_backward_rep (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    NRep m 2 (ReconstructBackwardRel S η) := by
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ c z y,
      Triple1 m c z y t ∧ ReconstructBackwardRel S η c z y)
    (by dsimp [ReconstructBackwardRel, ReconstructForwardRel]; fo_fixed)
  exact ⟨n, hn⟩

/-- An actual MLEST-coded arrow, as opposed to a function-valued
transformation between external type families. -/
noncomputable def reconstructedForward (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    H ⟶ reconstructedSlice S η :=
  huHomOfRelation (ReconstructForwardRel S η)
    (reconstruct_forward_law S η) (reconstruct_forward_rep S η)

noncomputable def reconstructedBackward (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    reconstructedSlice S η ⟶ H :=
  huHomOfRelation (ReconstructBackwardRel S η)
    (reconstruct_backward_law S η) (reconstruct_backward_rep S η)

theorem reconstructedForward_read (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F)
    (c y z : A) :
    Ter m 2 (reconstructedForward S η).val c y z ↔
      ReconstructForwardRel S η c y z :=
  huHomOfRelation_read (ReconstructForwardRel S η)
    (reconstruct_forward_law S η) (reconstruct_forward_rep S η) c y z

theorem reconstructedBackward_read (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F)
    (c z y : A) :
    Ter m 2 (reconstructedBackward S η).val c z y ↔
      ReconstructBackwardRel S η c z y :=
  huHomOfRelation_read (ReconstructBackwardRel S η)
    (reconstruct_backward_law S η) (reconstruct_backward_rep S η) c z y

/-- The first represented half of the slice reconstruction theorem:
H ≅ Σ_F Fib(η). Both inverse morphisms are grade-two coded. -/
noncomputable def reconstructedSliceIso (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    H ≅ reconstructedSlice S η where
  hom := reconstructedForward S η
  inv := reconstructedBackward S η
  hom_inv_id := by
    apply hu_hom_ext
    intro c y y'
    simp only [hu_comp_read, reconstructedForward_read, reconstructedBackward_read,
      hu_id_read]
    constructor
    · rintro ⟨z, ⟨x, hη, hpz⟩, ⟨x', hη', hpz'⟩⟩
      have hyy' : y = y' := (pair_coordinates hpz hpz').2
      exact ⟨(η.property.law.typed c y x hη).1, hyy'.symm⟩
    · rintro ⟨hy, rfl⟩
      obtain ⟨x, hη, _⟩ := η.property.law.total c y' hy
      obtain ⟨z, hpz⟩ := exists_pair S.theory.1.2.1 x y'
      exact ⟨z, ⟨x, hη, hpz⟩, ⟨x, hη, hpz⟩⟩
  inv_hom_id := by
    apply hu_hom_ext
    intro c z z'
    simp only [hu_comp_read, reconstructedBackward_read, reconstructedForward_read,
      hu_id_read]
    constructor
    · rintro ⟨y, ⟨x, hη, hpz⟩, ⟨x', hη', hpz'⟩⟩
      have hxx' : x = x' := nat_unique η.property.law hη hη'
      subst x'
      have hzz' : z = z' := pair_code_unique S.theory.1.1.ext1 hpz hpz'
      have hHy : (H.code.read m).fib c y :=
        (η.property.law.typed c y x hη).1
      exact ⟨(reconstructed_fiber_iff S η c z).mpr
        ⟨y, x, hHy, hη, hpz⟩, hzz'.symm⟩
    · rintro ⟨hz, rfl⟩
      obtain ⟨y, x, _hHy, hη, hpz⟩ :=
        (reconstructed_fiber_iff S η c z').mp hz
      exact ⟨y, ⟨x, hη, hpz⟩, ⟨x, hη, hpz⟩⟩


/-- The reconstruction isomorphism is over F: tagging a section and then
projecting its first coordinate recovers the original represented map η. -/
theorem reconstructedForward_over (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    reconstructedForward S η ≫
      sliceTotalProjection S F (sliceFiberPresheaf S η) = η := by
  apply hu_hom_ext
  intro c y x
  change Ter m 2 ((reconstructedForward S η ≫ sliceTotalProjection S F (sliceFiberPresheaf S η)).val) c y x ↔ Ter m 2 η.val c y x
  have hcomp := hu_comp_read (reconstructedForward S η) (sliceTotalProjection S F (sliceFiberPresheaf S η)) c y x
  simp only [hcomp, reconstructedForward_read, sliceTotalProjection_read]
  constructor
  · rintro ⟨z, ⟨x₀, hη, hpz⟩, ⟨_hz, y₀, hpz'⟩⟩
    have hx : x₀ = x := (pair_coordinates hpz hpz').1
    exact hx ▸ hη
  · intro hη
    obtain ⟨z, hpz⟩ := exists_pair S.theory.1.2.1 x y
    have hHy : (H.code.read m).fib c y :=
      (η.property.law.typed c y x hη).1
    have hz : ((reconstructedSlice S η).code.read m).fib c z :=
      (reconstructed_fiber_iff S η c z).mpr ⟨y, x, hHy, hη, hpz⟩
    have hzs : SliceTotalFiberRel S F (sliceFiberPresheaf S η) c z := by
      change ((sliceTotalPresheaf S F (sliceFiberPresheaf S η)).code.read m).fib c z at hz
      rw [sliceTotalPresheaf_read S F (sliceFiberPresheaf S η)] at hz
      exact hz
    exact ⟨z, ⟨x, hη, hpz⟩, ⟨hzs, y, hpz⟩⟩

/-- The inverse reconstruction map also commutes with the slice
projection. Together these equations show that the isomorphism above
is an isomorphism **in the presheaf slice** over F. -/
theorem reconstructedBackward_over (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    reconstructedBackward S η ≫ η =
      sliceTotalProjection S F (sliceFiberPresheaf S η) := by
  apply hu_hom_ext
  intro c z x
  simp only [hu_comp_read, reconstructedBackward_read, sliceTotalProjection_read]
  constructor
  · rintro ⟨y, ⟨x₀, hη₀, hpz⟩, hη⟩
    have hx : x₀ = x := nat_unique η.property.law hη₀ hη
    subst x₀
    have hHy : (H.code.read m).fib c y :=
      (η.property.law.typed c y x hη).1
    have hz : SliceTotalFiberRel S F (sliceFiberPresheaf S η) c z := by
      have hr : ((reconstructedSlice S η).code.read m).fib c z :=
        (reconstructed_fiber_iff S η c z).mpr ⟨y, x, hHy, hη, hpz⟩
      change ((sliceTotalPresheaf S F (sliceFiberPresheaf S η)).code.read m).fib c z at hr
      rw [sliceTotalPresheaf_read S F (sliceFiberPresheaf S η)] at hr
      exact hr
    exact ⟨hz, y, hpz⟩
  · rintro ⟨hz, y, hpz⟩
    have hrecon : ((reconstructedSlice S η).code.read m).fib c z := by
      change ((sliceTotalPresheaf S F (sliceFiberPresheaf S η)).code.read m).fib c z
      rw [sliceTotalPresheaf_read S F (sliceFiberPresheaf S η)]
      exact hz
    obtain ⟨y', x', _hHy, hη', hpz'⟩ :=
      (reconstructed_fiber_iff S η c z).mp hrecon
    obtain ⟨hx, hy⟩ := pair_coordinates hpz hpz'
    subst x'
    subst y'
    exact ⟨y, ⟨x, hη', hpz⟩, hη'⟩

end MLEST.HUInfinity.ChangeOfSite
