import MLEST.HUInfinity.ChangeOfSiteSliceGraphLemmas

/-!
# Stage 9: bundling the tagged dependent-sum presheaf at grade two

This is the exact bridge from the Stage 8 HU graph labels plus Stage 9
five-clause `PshLaw` to an *actual* represented `HUPresheaf S`.
Only existing fixed comprehension and HU-closure principles are used.

This is a source-level proof candidate, NOT a compiled Lean certificate.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- Semantic readout of the tagged total-family presheaf. -/
def SliceTotalPData (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) : PData A where
  fib := SliceTotalFiberRel S F G
  act := SliceTotalActionRel S F G

/-- Existing Stage 8 labels witness grade-two representability of both
relations of the Stage 9 total-family presheaf. -/
theorem slice_total_grade_two_rep
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    PRep m 2 (SliceTotalPData S F G) := by
  obtain ⟨p, hpU, hp⟩ := slice_total_fiber_label S F G
  obtain ⟨q, hqU, hq⟩ := slice_total_action_label S F G
  exact ⟨p, q, hp, hq⟩

/-- Every tagged value has HU coordinates, and its primitive pair code
is hereditary uniform. -/
theorem slice_total_value_hu
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c z : A} (hz : SliceTotalFiberRel S F G c z) : HU m z := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨x, y, o, hp, hpo, hx, hy⟩ := hz
  exact hu_pair L.comp L.uc S.theory.1.1.ext1
    (presheaf_value_hu F.valid hx) (presheaf_value_hu G.valid hy) hp

/-- The **represented** HU dependent-sum presheaf exists with exactly the
intended fiber and restriction graphs. This is conditional on Lean
compiling both the Stage 7 site and the Stage 9 action-law source. -/
theorem slice_total_presheaf_exists
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    ∃ K : HUPresheaf S, K.code.read m = SliceTotalPData S F G := by
  apply hu_presheaf_of_rep S
  · exact slice_total_presheaf_law S F G
  · intro c z hz
    exact slice_total_value_hu S F G hz
  · exact slice_total_grade_two_rep S F G

/-- A chosen represented totalization, constructed from previously
proved existence, rather than a new axiom for sums of large families. -/
noncomputable def sliceTotalPresheaf
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) : HUPresheaf S :=
  Classical.choose (slice_total_presheaf_exists S F G)

/-- Exact grade-two readout of the chosen totalization. -/
theorem sliceTotalPresheaf_read
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    (sliceTotalPresheaf S F G).code.read m = SliceTotalPData S F G :=
  Classical.choose_spec (slice_total_presheaf_exists S F G)

end MLEST.HUInfinity.ChangeOfSite

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- The first-coordinate projection is a natural relation from the
represented total presheaf to its base F. Every restriction square is
proved using uniqueness of restrictions in F, rather than presuming an
external natural transformation can be represented. -/
theorem slice_total_projection_natlaw
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (K : HUPresheaf S)
    (hK : K.code.read m = SliceTotalPData S F G) :
    NatLaw m S.cat (K.code.read m) (F.code.read m)
      (SliceTotalProjectionRel S F G) := by
  rw [hK]
  constructor
  · intro c z x hproj
    exact ⟨hproj.1, slice_total_projection_target S F G hproj⟩
  · intro c z hz
    exact slice_total_projection_exists_unique S F G hz
  · intro c d u z z' x x' hu hact hproj hFx
    obtain ⟨c₀, d₀, hbase, hzin, hzout⟩ :=
      slice_total_action_typed S F G hact
    obtain ⟨hceq, hdeq⟩ := hom_ends S.laws hbase hu
    subst c₀
    subst d₀
    obtain ⟨x₀, y₀, x₁, y₁, a, hpz, hpz', hpa, hFact, hGact⟩ := hact
    obtain ⟨_, y, hp⟩ := hproj
    have hx₀ : x₀ = x := (pair_coordinates hpz hp).1
    subst x₀
    have hx₁ : x₁ = x' := act_unique F.valid.law hFact hFx
    subst x₁
    exact ⟨hzout, y₁, hpz'⟩

/-- Existing `natural_code_of_grade_two` bundles the projection's grade-two
exact graph into a *real* `NaturalCode` of the original MLEST carrier. -/
theorem slice_total_projection_code
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    ∃ n, NaturalCode m S.cat (sliceTotalPresheaf S F G).code F.code n ∧
      ∀ c z x, Ter m 2 n c z x ↔ SliceTotalProjectionRel S F G c z x := by
  obtain ⟨n, hnHU, hn⟩ := slice_total_projection_label S F G
  exact natural_code_of_grade_two S.theory S.objects_hu
    (sliceTotalPresheaf S F G).valid F.valid
    (slice_total_projection_natlaw S F G (sliceTotalPresheaf S F G)
      (sliceTotalPresheaf_read S F G)) ⟨n, hn⟩

/-- A genuine morphism in the original category of represented HU
presheaves, not just a metatheoretic map of families. -/
noncomputable def sliceTotalProjection
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    sliceTotalPresheaf S F G ⟶ F :=
  ⟨Classical.choose (slice_total_projection_code S F G),
    (Classical.choose_spec (slice_total_projection_code S F G)).1⟩

/-- The represented projection has exactly the expected first-coordinate
relation at every object and tagged section. -/
theorem sliceTotalProjection_read
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (c z x : A) :
    Ter m 2 (sliceTotalProjection S F G).val c z x ↔
      SliceTotalProjectionRel S F G c z x :=
  (Classical.choose_spec (slice_total_projection_code S F G)).2 c z x

end MLEST.HUInfinity.ChangeOfSite
