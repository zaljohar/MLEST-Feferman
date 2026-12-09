import MLEST.HUInfinity.SheafificationSpecification

/-!
# Represented sieve constructions and covering refinements

Verification scope is recorded in `HU_SHEAFIFICATION_STATUS.md`.
All constructed sieves are actual grade-two labels with HU proofs. Their
first-extension equations keep the varying-container syntax at level one.
No arbitrary external subset comprehension or sheafification assumption is
used in these constructions.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- A fixed-container definable subset of the HU arrow object has an
actual HU representative with the required first-extension equation. -/
theorem first_represent_arrow_subset (U : UnlimitedTheory m)
    {C : CatFields A} (hC : HU m C.arrows) {P : A → Prop}
    (hP : FixedDefAt m 2 P) (hbound : ∀ u, P u → m 2 u C.arrows) :
    ∃ s, HU m s ∧ Rep m 1 s P := by
  obtain ⟨s, hs⟩ := fixed_comprehend (U.2.1 2 le_rfl) hP
  have hu : HU m s := hu_collection (U.1.1.levels 2 le_rfl).comp
    (U.1.1.levels 2 le_rfl).uc
    (fun u h => hu_member2 hC (hbound u ((hs u).mp h)))
  exact ⟨s, hu, fun u => (hu_uniform hu u).trans (hs u)⟩

theorem maximal_is_sieve {C : CatFields A} (L : CatLaws m C)
    {c s : A} (hs : MaximalSieve m C c s) : SieveOn m C c s := by
  constructor
  · intro u hu
    obtain ⟨ha, ht⟩ := (hs u).mp hu
    obtain ⟨d, hd, _⟩ := L.1.2 u ha
    exact ⟨ha, d, hd.2, ht⟩
  · intro d e u v w hu hv hw _
    exact (hs w).mpr ⟨(co_exact L hw).2, (co_hom L hv hu hw).2⟩

theorem maximal_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC : HU m C.arrows) (c : A) :
    ∃ s, HU m s ∧ MaximalSieve m C c s ∧ SieveOn m C c s := by
  obtain ⟨s, hu, hs⟩ := first_represent_arrow_subset U hC
    (P := fun u => m 2 u C.arrows ∧ Graph2 m C.target u c)
    (by fo_fixed) (fun _ h => h.1)
  exact ⟨s, hu, hs, maximal_is_sieve L hs⟩

theorem maximal_unique (ext : Ext m 1) {C : CatFields A} {c s t : A}
    (hs : MaximalSieve m C c s) (ht : MaximalSieve m C c t) : s = t :=
  ext s t (fun u => (hs u).trans (ht u).symm)

theorem maximal_covers (ext : Ext m 1) {C : CatFields A} {J c s : A}
    (hJ : TopologyOn m C J) (hc : Ob m C c)
    (hs : MaximalSieve m C c s) : Covers m J c s := by
  obtain ⟨t, ht, hcover⟩ := hJ.maximal c hc
  have he : t = s := maximal_unique ext ht hs
  exact he ▸ hcover

theorem pullback_unique (ext : Ext m 1) {C : CatFields A} {u s t v : A}
    (ht : PullbackSieve m C u s t) (hv : PullbackSieve m C u s v) : t = v :=
  ext t v (fun x => (ht x).trans (hv x).symm)

theorem pullback_is_sieve {C : CatFields A} (L : CatLaws m C)
    {c d u s t : A} (hu : Hom m C c d u) (hs : SieveOn m C d s)
    (ht : PullbackSieve m C u s t) : SieveOn m C c t := by
  constructor
  · intro v hv
    obtain ⟨a, b, d', w, hv', hu', _, _⟩ := (ht v).mp hv
    obtain ⟨rfl, rfl⟩ := hom_ends L hu' hu
    exact ⟨(graph_endpoints L.1 hv'.1).1, a, hv'⟩
  · intro a b f g h hf hg hfg hft
    obtain ⟨a', c', d', w, hf', hu', huf, hws⟩ := (ht f).mp hft
    obtain ⟨hcc, hdd⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    obtain ⟨haa, _⟩ := hom_ends L hf' hf
    subst a'
    have hh : Hom m C b c h := co_hom L hg hf hfg
    have hw : Hom m C a d w := co_hom L hf hu huf
    obtain ⟨q, huq, _⟩ := co_exists L hh hu
    obtain ⟨k, hwk, _⟩ := co_exists L hg hw
    have he : q = k := co_assoc L hfg huf huq hwk
    have hks : m 1 k s := hs.downward a b w g k hw hg hwk hws
    exact (ht h).mpr ⟨b, c, d, q, hh, hu, huq, he.symm ▸ hks⟩

theorem pullback_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC : HU m C.arrows) {c d u s : A}
    (hu : Hom m C c d u) (hs : SieveOn m C d s) :
    ∃ t, HU m t ∧ PullbackSieve m C u s t ∧ SieveOn m C c t := by
  obtain ⟨t, htU, ht⟩ := first_represent_arrow_subset U hC
    (P := fun v => ∃ a b c w,
      Hom m C a b v ∧ Hom m C b c u ∧ Co m C u v w ∧ m 1 w s)
    (by fo_fixed) (by
      rintro v ⟨a, b, c, w, hv, _, _, _⟩
      exact (graph_endpoints L.1 hv.1).1)
  exact ⟨t, htU, ht, pullback_is_sieve L hu hs ht⟩

/-- If an arrow is already in a sieve, its inverse image is maximal. -/
theorem pullback_maximal_of_member {C : CatFields A} (L : CatLaws m C)
    {c d u s t : A} (hu : Hom m C c d u) (hs : SieveOn m C d s)
    (huS : m 1 u s) (ht : PullbackSieve m C u s t) :
    MaximalSieve m C c t := by
  intro v
  constructor
  · intro hv
    obtain ⟨ha, a, hhom⟩ := (pullback_is_sieve L hu hs ht).typed v hv
    exact ⟨ha, hhom.2⟩
  · rintro ⟨ha, hvtarget⟩
    obtain ⟨a, hsource, _⟩ := L.1.2 v ha
    have hv : Hom m C a c v := ⟨hsource.2, hvtarget⟩
    obtain ⟨w, hw, _⟩ := co_exists L hv hu
    exact (ht v).mpr ⟨a, c, d, w, hv, hu, hw,
      hs.downward c a u v w hu hv hw huS⟩

theorem pullback_mono {C : CatFields A} {u s s' t t' : A}
    (h : Sub m 1 s s') (ht : PullbackSieve m C u s t)
    (ht' : PullbackSieve m C u s' t') : Sub m 1 t t' := by
  intro v hv
  obtain ⟨a, b, c, w, hv', hu, hw, hws⟩ := (ht v).mp hv
  exact (ht' v).mpr ⟨a, b, c, w, hv', hu, hw, h w hws⟩

/-- Endpoint-normalized form of the exact inverse-image equation. -/
theorem pullback_mem_iff {C : CatFields A} (L : CatLaws m C)
    {c d u s t : A} (hu : Hom m C c d u)
    (ht : PullbackSieve m C u s t) (v : A) :
    m 1 v t ↔ ∃ a w, Hom m C a c v ∧ Co m C u v w ∧ m 1 w s := by
  constructor
  · intro hv
    obtain ⟨a, b, d', w, hv', hu', hw, hws⟩ := (ht v).mp hv
    obtain ⟨rfl, rfl⟩ := hom_ends L hu' hu
    exact ⟨a, w, hv', hw, hws⟩
  · rintro ⟨a, w, hv, hw, hws⟩
    exact (ht v).mpr ⟨a, c, d, w, hv, hu, hw, hws⟩

theorem pullback_identity {C : CatFields A} (L : CatLaws m C)
    {c i s : A} (hi : Id m C c i) (hs : SieveOn m C c s) :
    PullbackSieve m C i s s := by
  intro v
  constructor
  · intro hv
    obtain ⟨_, a, hva⟩ := hs.typed v hv
    exact ⟨a, c, c, v, hva, ident_hom L hi, co_leftId L hva hi, hv⟩
  · rintro ⟨a, b, c', w, hv, hi', hw, hws⟩
    obtain ⟨rfl, rfl⟩ := hom_ends L hi' (ident_hom L hi)
    have he : w = v := co_unique L hw (co_leftId L hv hi)
    exact he ▸ hws

/-- Pullback along a composite is the successive represented pullback.
This is equality of extensions, independent of any choice of labels. -/
theorem pullback_composite {C : CatFields A} (L : CatLaws m C)
    {a b c u v w s t p : A} (hu : Hom m C b c u) (hv : Hom m C a b v)
    (hw : Co m C u v w) (ht : PullbackSieve m C u s t)
    (hp : PullbackSieve m C v t p) : PullbackSieve m C w s p := by
  have hwh : Hom m C a c w := co_hom L hv hu hw
  intro f
  constructor
  · intro hf
    obtain ⟨d, k, hfd, hk, hkt⟩ := (pullback_mem_iff L hv hp f).mp hf
    obtain ⟨e, l, _, hl, hls⟩ := (pullback_mem_iff L hu ht k).mp hkt
    obtain ⟨q, hq, _⟩ := co_exists L hfd hwh
    have he : l = q := co_assoc L hk hw hl hq
    exact ⟨d, a, c, q, hfd, hwh, hq, he ▸ hls⟩
  · rintro ⟨d, a', c', q, hfd, hw', hq, hqs⟩
    obtain ⟨rfl, rfl⟩ := hom_ends L hw' hwh
    obtain ⟨k, hk, hkh⟩ := co_exists L hfd hv
    obtain ⟨l, hl, _⟩ := co_exists L hkh hu
    have he : l = q := co_assoc L hk hw hl hq
    have hkt : m 1 k t := (pullback_mem_iff L hu ht k).mpr
      ⟨d, l, hkh, hl, he.symm ▸ hqs⟩
    exact (pullback_mem_iff L hv hp f).mpr ⟨d, k, hfd, hk, hkt⟩

/-- Exact intersection of the represented first extensions. -/
def IntersectionSieve (m : Membership A) (s t i : A) : Prop :=
  ∀ u, m 1 u i ↔ m 1 u s ∧ m 1 u t

theorem intersection_is_sieve {C : CatFields A} {c s t i : A}
    (hs : SieveOn m C c s) (ht : SieveOn m C c t)
    (hi : IntersectionSieve m s t i) : SieveOn m C c i := by
  constructor
  · intro u hu
    exact hs.typed u ((hi u).mp hu).1
  · intro d e u v w hu hv hw hui
    obtain ⟨hus, hut⟩ := (hi u).mp hui
    exact (hi w).mpr ⟨hs.downward d e u v w hu hv hw hus,
      ht.downward d e u v w hu hv hw hut⟩

theorem intersection_exists (U : UnlimitedTheory m) {C : CatFields A}
    (hC : HU m C.arrows) {c s t : A}
    (hs : SieveOn m C c s) (ht : SieveOn m C c t) :
    ∃ i, HU m i ∧ IntersectionSieve m s t i ∧ SieveOn m C c i := by
  obtain ⟨i, hiU, hi⟩ := first_represent_arrow_subset U hC
    (P := fun u => m 1 u s ∧ m 1 u t)
    (by fo_fixed) (fun u h => (hs.typed u h.1).1)
  exact ⟨i, hiU, hi, intersection_is_sieve hs ht hi⟩

theorem intersection_unique (ext : Ext m 1) {s t i j : A}
    (hi : IntersectionSieve m s t i) (hj : IntersectionSieve m s t j) : i = j :=
  ext i j (fun u => (hi u).trans (hj u).symm)

theorem intersection_sub_left {s t i : A}
    (hi : IntersectionSieve m s t i) : Sub m 1 i s :=
  fun u hu => ((hi u).mp hu).1

theorem intersection_sub_right {s t i : A}
    (hi : IntersectionSieve m s t i) : Sub m 1 i t :=
  fun u hu => ((hi u).mp hu).2

/-- When u is in s, pulling back s intersect t gives the same represented
inverse image as pulling back t alone. -/
theorem pullback_intersection_of_member {C : CatFields A} (L : CatLaws m C)
    {c d u s t i v : A} (hu : Hom m C d c u)
    (hs : SieveOn m C c s) (huS : m 1 u s)
    (hi : IntersectionSieve m s t i) (hv : PullbackSieve m C u t v) :
    PullbackSieve m C u i v := by
  intro f
  constructor
  · intro hf
    obtain ⟨a, b, c', w, hf', hu', hw, hwt⟩ := (hv f).mp hf
    obtain ⟨hbd, hcc⟩ := hom_ends L hu' hu
    subst b
    subst c'
    have hws : m 1 w s := hs.downward d a u f w hu hf' hw huS
    exact ⟨a, d, c, w, hf', hu, hw, (hi w).mpr ⟨hws, hwt⟩⟩
  · rintro ⟨a, b, c', w, hf', hu', hw, hwi⟩
    exact (hv f).mpr ⟨a, b, c', w, hf', hu', hw, ((hi w).mp hwi).2⟩

/-- Covering sieves are upward closed among represented sieves. -/
theorem cover_upward (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC : HU m C.arrows) {J c s t : A}
    (hJ : TopologyOn m C J) (hcover : Covers m J c s)
    (ht : SieveOn m C c t) (hst : Sub m 1 s t) : Covers m J c t := by
  apply hJ.local_character c s t hcover ht
  intro d u hu hus
  obtain ⟨v, _, hv, _⟩ := pullback_exists U L hC hu ht
  have hmax := pullback_maximal_of_member L hu ht (hst u hus) hv
  exact ⟨v, hv, maximal_covers U.1.1.ext1 hJ (hom_objs L hu).1 hmax⟩

/-- Finite intersections of represented covers are represented covers. -/
theorem cover_intersection {C : CatFields A} (L : CatLaws m C)
    {J c s t i : A} (hJ : TopologyOn m C J)
    (hs : Covers m J c s) (ht : Covers m J c t)
    (hi : IntersectionSieve m s t i) : Covers m J c i := by
  have hsieve := (cover_typed hJ hs).2
  have htieve := (cover_typed hJ ht).2
  apply hJ.local_character c s i hs (intersection_is_sieve hsieve htieve hi)
  intro d u hu hus
  obtain ⟨v, hv, hvcover⟩ := hJ.pullback d c u t hu ht
  exact ⟨v, pullback_intersection_of_member L hu hsieve hus hi hv, hvcover⟩

/-- The common refinement needed by the plus equivalence relation exists
as an HU label and is a covering sieve. -/
theorem cover_common_refinement (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC : HU m C.arrows) {J c s t : A}
    (hJ : TopologyOn m C J) (hs : Covers m J c s) (ht : Covers m J c t) :
    ∃ i, HU m i ∧ Covers m J c i ∧ IntersectionSieve m s t i := by
  obtain ⟨i, hiU, hi, _⟩ := intersection_exists U hC
    (cover_typed hJ hs).2 (cover_typed hJ ht).2
  exact ⟨i, hiU, cover_intersection L hJ hs ht hi, hi⟩

end MLEST.HUInfinity.Sheafification
