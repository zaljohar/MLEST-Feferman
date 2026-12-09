import MLEST.HUInfinity.SheafPlusPresheaf

/-!
# The actual represented unit into the plus presheaf

The unit uses canonical maximal-sieve matching families and the literal
quotient projection. Totality, uniqueness, naturality, local representation,
and the local-equality criterion are proved from the constructed objects.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

/-- The graph-value relation of the plus unit. All varying matching
and sieve containers are read at membership one. -/
def PlusUnit (m : Membership A) (C : CatFields A) (F : PresheafCode A)
    (M p c x e : A) : Prop :=
  (F.read m).fib c x ∧ ∃ s f z,
    MaximalSieve m C c s ∧
    (∀ u y, FirstGraph2 m f u y ↔ CanonicalMatchingRead m F s x u y) ∧
    m 2 z M ∧ Triple1 m c s f z ∧ Graph2 m p z e

theorem plus_unit_typed {C : CatFields A} {F : PresheafCode A}
    {M p c x e : A} (h : PlusUnit m C F M p c x e) :
    (F.read m).fib c x ∧ PlusFiber m M p c e := by
  obtain ⟨hx, s, f, z, _hs, _read, hz, ht, hpz⟩ := h
  exact ⟨hx, z, s, f, hz, ht, hpz⟩

/-- Every original section has a represented canonical class. -/
theorem plus_unit_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p)
    {c x : A} (hx : (F.read m).fib c x) :
    ∃ e, PlusUnit m C F M p c x e := by
  obtain ⟨s, _hsU, hs, _hsieve⟩ := maximal_exists U L hC1 c
  have hcover : Covers m J c s :=
    maximal_covers U.1.1.ext1 hJ (HF.law.typedFib c x hx) hs
  obtain ⟨f, _hfU, hf, _ham, read⟩ := canonical_matching_exists U L hC1 HF hs hx
  obtain ⟨z, ht⟩ := exists_triple U.1.2.1 c s f
  have hz : m 2 z M := (H.matching z).mpr ⟨c, s, f, ht, hcover, hf⟩
  obtain ⟨e, he, _unique⟩ := H.quotient.projection.2 z hz
  exact ⟨e, hx, s, f, z, hs, read, hz, ht, he.2⟩

/-- The unit's output label is independent of canonical-graph witnesses. -/
theorem plus_unit_unique (U : UnlimitedTheory m) {C : CatFields A}
    {J M r q p : A} {F : PresheafCode A}
    (H : PlusObjectOn m C J F M r q p) {c x e e' : A}
    (he : PlusUnit m C F M p c x e) (he' : PlusUnit m C F M p c x e') :
    e = e' := by
  obtain ⟨_hx, s, f, z, hs, read, hz, ht, hpz⟩ := he
  obtain ⟨_hx', t, g, w, htmax, read', hw, htw, hpw⟩ := he'
  have hst : s = t := maximal_unique U.1.1.ext1 hs htmax
  subst t
  have hcover := (matching_object_at H.matching hz ht).1
  apply (plus_projection_eq_iff_local U H hpz hpw ht htw).mpr
  exact ⟨s, hcover, (fun _ h => h), (fun _ h => h),
    fun u y _hu => (read u y).trans (read' u y).symm⟩

theorem plus_unit_total (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p)
    {c x : A} (hx : (F.read m).fib c x) :
    ∃! e, PlusUnit m C F M p c x e := by
  obtain ⟨e, he⟩ := plus_unit_exists U L hC1 hJ HF H hx
  exact ⟨e, he, fun e' he' => plus_unit_unique U H he' he⟩

/-- Restricting a projected matching family along one of its members
lands in the unit image of the matching family's value there. -/
theorem plus_local_section (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p)
    {c d u s f z x e e' : A} (hu : Hom m C d c u)
    (htz : Triple1 m c s f z) (hpz : Graph2 m p z e)
    (hux : FirstGraph2 m f u x) (hact : PlusAct m C M p u e e') :
    PlusUnit m C F M p d x e' := by
  have hz : m 2 z M := (graph_endpoints H.quotient.projection hpz).1
  obtain ⟨hcover, hmatch⟩ := matching_object_at H.matching hz htz
  have huS : m 1 u s := (matching_read_typed hmatch hux).1
  have hfx : (F.read m).fib d x := (matching_read_at L hmatch hu hux).2
  obtain ⟨t, ht, htcover⟩ := hJ.pullback d c u s hu hcover
  have htmax : MaximalSieve m C d t :=
    pullback_maximal_of_member L hu hmatch.sieve huS ht
  obtain ⟨g, _hgU, hg, read⟩ := matching_restrict_exists U L hC1 HF hu hmatch ht
  have canonical : ∀ v y, FirstGraph2 m g v y ↔ CanonicalMatchingRead m F t x v y :=
    fun v y => (read v y).trans (restricted_read_of_member L HF hu hmatch ht hux v y)
  obtain ⟨w, htw⟩ := exists_triple U.1.2.1 d t g
  have hw : m 2 w M := (H.matching w).mpr ⟨d, t, g, htw, htcover, hg⟩
  obtain ⟨e'', he'', _unique⟩ := H.quotient.projection.2 w hw
  have hact' : PlusAct m C M p u e e'' :=
    plus_act_of_restriction hu hz htz hw htw ht read hpz he''.2
  have heq : e'' = e' := plus_act_unique U L hJ H hact' hact
  subst e''
  exact ⟨hfx, t, g, w, htmax, canonical, hw, htw, he''.2⟩

theorem plus_unit_natural (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p)
    {c d u x x' e e' : A} (hu : Hom m C d c u)
    (hxx : (F.read m).act u x x') (he : PlusUnit m C F M p c x e)
    (hee : PlusAct m C M p u e e') : PlusUnit m C F M p d x' e' := by
  obtain ⟨_hx, s, f, z, hs, read, _hz, ht, hpz⟩ := he
  have hus : m 1 u s := (hs u).mpr ⟨(graph_endpoints L.1 hu.1).1, hu.2⟩
  have hux : FirstGraph2 m f u x' := (read u x').mpr ⟨hus, hxx⟩
  exact plus_local_section U L hC1 hJ HF H hu ht hpz hux hee

theorem plus_unit_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p) :
    NatLaw m C (F.read m) (PlusData m C M p) (PlusUnit m C F M p) := by
  constructor
  · intro c x e he
    exact plus_unit_typed he
  · intro c x hx
    exact plus_unit_total U L hC1 hJ HF H hx
  · intro c d u x x' e e' hu hxx he hee
    exact plus_unit_natural U L hC1 hJ HF H hu hxx he hee

/-- The local-equality predicate uses represented covering sieves and
the fixed action graph of the input presheaf. -/
def LocallyEqualSections (m : Membership A) (C : CatFields A) (J : A)
    (F : PresheafCode A) (c x y : A) : Prop :=
  ∃ s, Covers m J c s ∧ ∀ u z, m 1 u s →
    ((F.read m).act u x z ↔ (F.read m).act u y z)

/-- Equality of unit outputs is exactly local equality of sections. -/
theorem plus_unit_eq_iff_local (U : UnlimitedTheory m) {C : CatFields A}
    {J M r q p : A} {F : PresheafCode A} (hJ : TopologyOn m C J)
    (H : PlusObjectOn m C J F M r q p) {c x y e e' : A}
    (he : PlusUnit m C F M p c x e) (he' : PlusUnit m C F M p c y e') :
    e = e' ↔ LocallyEqualSections m C J F c x y := by
  obtain ⟨_hx, s, f, z, hs, read, _hz, htz, hpz⟩ := he
  obtain ⟨_hy, t, g, w, ht, read', _hw, htw, hpw⟩ := he'
  rw [plus_projection_eq_iff_local U H hpz hpw htz htw]
  constructor
  · rintro ⟨i, hi, his, hit, agree⟩
    refine ⟨i, hi, ?_⟩
    intro u a hui
    constructor
    · intro hxa
      have hfa : FirstGraph2 m f u a := (read u a).mpr ⟨his u hui, hxa⟩
      exact ((read' u a).mp ((agree u a hui).mp hfa)).2
    · intro hya
      have hga : FirstGraph2 m g u a := (read' u a).mpr ⟨hit u hui, hya⟩
      exact ((read u a).mp ((agree u a hui).mpr hga)).2
  · rintro ⟨i, hi, heq⟩
    have isieve := (cover_typed hJ hi).2
    have his : Sub m 1 i s := by
      intro u hui
      obtain ⟨ha, d, hu⟩ := isieve.typed u hui
      exact (hs u).mpr ⟨ha, hu.2⟩
    have hit : Sub m 1 i t := by
      intro u hui
      obtain ⟨ha, d, hu⟩ := isieve.typed u hui
      exact (ht u).mpr ⟨ha, hu.2⟩
    refine ⟨i, hi, his, hit, ?_⟩
    intro u a hui
    constructor
    · intro hfa
      exact (read' u a).mpr ⟨hit u hui, (heq u a hui).mp ((read u a).mp hfa).2⟩
    · intro hga
      exact (read u a).mpr ⟨his u hui, (heq u a hui).mpr ((read' u a).mp hga).2⟩

theorem plus_unit_injective_of_separated (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p)
    (sep : IsSeparated m C J F) {c x y e : A}
    (hx : PlusUnit m C F M p c x e) (hy : PlusUnit m C F M p c y e) : x = y := by
  obtain ⟨s, hs, heq⟩ := (plus_unit_eq_iff_local U hJ H hx hy).mp rfl
  exact separated_local_equality U L hC1 hJ HF sep hs hx.1 hy.1 heq

/- The graph-value unit is represented by one exact HU label and is a
natural transformation into the already constructed plus presheaf. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem hu_plus_unit (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p)
    (hG : G.read m = PlusData m C M p) :
    ∃ eta, NaturalCode m C F G eta ∧
      ∀ c x e, Ter m 2 eta c x e ↔ PlusUnit m C F M p c x e := by
  have L2 := U.1.1.levels 2 le_rfl
  have HE : ∃ eta, ExactTer m 2 eta (PlusUnit m C F M p) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨eta, heta⟩ := HE
  have hetaHU : HU m eta := by
    apply hu_exact_ter L2.comp L2.uc U.1.1.ext1 heta
    intro c x e he
    have htyped := plus_unit_typed he
    exact ⟨hu_member2 hC0 (HF.law.typedFib c x htyped.1),
      presheaf_value_hu HF htyped.1,
      hu_member2 H.object_hu (plus_fiber_typed hJ H htyped.2).2⟩
  have read : ∀ c x e, Ter m 2 eta c x e ↔ PlusUnit m C F M p c x e :=
    fun c x e => ter_read U.1.2.1 heta c x e
  have eq : Ter m 2 eta = PlusUnit m C F M p := by
    funext c x e
    exact propext (read c x e)
  have Heta : NaturalCode m C F G eta := by
    constructor
    · exact hetaHU
    · rw [eq]
      exact heta
    · rw [eq, hG]
      exact plus_unit_law U L hC1 hJ HF H
  exact ⟨eta, Heta, read⟩

end MLEST.HUInfinity.Sheafification
