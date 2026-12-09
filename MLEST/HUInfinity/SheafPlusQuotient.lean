import MLEST.HUInfinity.SheafMatching
import MLEST.HUInfinity.SheafSites

/-!
# The represented HU object of local matching-family classes

Verification status is recorded in HU_SHEAFIFICATION_STATUS.md.

The relation identifies matching families over the same base object when
they agree on a represented common covering refinement. Reflexivity,
symmetry and transitivity are proved from the topology laws, including
the constructed intersection of covers. The relation is then represented
at membership two and the preceding HU effective quotient is applied.

This is the actual quotient-object step of the plus construction. The
presheaf action, unit and sheafification universal property are separate
obligations, not assumptions of these results.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

/-- Equality of the represented matching-family readouts on a specified
first-membership sieve. All varying graph containers occur at grade one. -/
def AgreeOn (m : Membership A) (f g i : A) : Prop :=
  ∀ u x, m 1 u i → (FirstGraph2 m f u x ↔ FirstGraph2 m g u x)

/-- A represented covering refinement on which two families agree. -/
def LocalRefinement (m : Membership A) (J c s f t g : A) : Prop :=
  ∃ i, Covers m J c i ∧ Sub m 1 i s ∧ Sub m 1 i t ∧ AgreeOn m f g i

theorem local_refinement_refl {J c s f : A} (hs : Covers m J c s) :
    LocalRefinement m J c s f s f :=
  ⟨s, hs, (fun _ h => h), (fun _ h => h), fun _ _ _ => Iff.rfl⟩

theorem local_refinement_symm {J c s f t g : A}
    (h : LocalRefinement m J c s f t g) : LocalRefinement m J c t g s f := by
  obtain ⟨i, hi, his, hit, agree⟩ := h
  exact ⟨i, hi, hit, his, fun u x hu => (agree u x hu).symm⟩

theorem local_refinement_trans (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J : A}
    (hJ : TopologyOn m C J) {c s f t g v h : A}
    (hfg : LocalRefinement m J c s f t g)
    (hgh : LocalRefinement m J c t g v h) :
    LocalRefinement m J c s f v h := by
  obtain ⟨i, hi, his, _hit, agreeI⟩ := hfg
  obtain ⟨j, hj, _hjt, hjv, agreeJ⟩ := hgh
  obtain ⟨k, _hkU, hkCover, hk⟩ := cover_common_refinement U L hC1 hJ hi hj
  refine ⟨k, hkCover, ?_, ?_, ?_⟩
  · intro u hu
    exact his u ((hk u).mp hu).1
  · intro u hu
    exact hjv u ((hk u).mp hu).2
  · intro u x hu
    exact (agreeI u x ((hk u).mp hu).1).trans (agreeJ u x ((hk u).mp hu).2)

/-- The local equivalence relation on the fixed object of covering matching
triples. It includes both endpoint bounds and a common base-object tag. -/
def LocalEquivalent (m : Membership A) (J M z w : A) : Prop :=
  m 2 z M ∧ m 2 w M ∧ ∃ c s f t g,
    Triple1 m c s f z ∧ Triple1 m c t g w ∧
      LocalRefinement m J c s f t g

theorem local_equivalent_refl {C : CatFields A} {J M : A}
    {F : PresheafCode A} (HM : MatchingObjectOn m C J F M)
    {z : A} (hz : m 2 z M) : LocalEquivalent m J M z z := by
  obtain ⟨c, s, f, ht, hs, _hf⟩ := (HM z).mp hz
  exact ⟨hz, hz, c, s, f, s, f, ht, ht, local_refinement_refl hs⟩

theorem local_equivalent_symm {J M z w : A}
    (h : LocalEquivalent m J M z w) : LocalEquivalent m J M w z := by
  obtain ⟨hz, hw, c, s, f, t, g, hzs, hwt, hlocal⟩ := h
  exact ⟨hw, hz, c, t, g, s, f, hwt, hzs, local_refinement_symm hlocal⟩

theorem local_equivalent_trans (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J : A}
    (hJ : TopologyOn m C J) {M z w v : A}
    (hzw : LocalEquivalent m J M z w) (hwv : LocalEquivalent m J M w v) :
    LocalEquivalent m J M z v := by
  obtain ⟨hz, _hw, c, s, f, t, g, hzs, hwt, refineZW⟩ := hzw
  obtain ⟨_hw', hv, d, u, g', k, h, hwu, hvk, refineWV⟩ := hwv
  obtain ⟨hd, hu, hg⟩ := triple_coordinates hwt hwu
  subst d
  subst u
  subst g'
  exact ⟨hz, hv, c, s, f, k, h, hzs, hvk,
    local_refinement_trans U L hC1 hJ refineZW refineWV⟩

/-- When the two triples are already supplied, local equivalence is exactly
the covering-refinement condition on those actual graph labels. -/
theorem local_equivalent_iff_refinement {J M z w c s f t g : A}
    (hz : m 2 z M) (hw : m 2 w M)
    (htz : Triple1 m c s f z) (htw : Triple1 m c t g w) :
    LocalEquivalent m J M z w ↔ LocalRefinement m J c s f t g := by
  constructor
  · rintro ⟨_hz, _hw, d, s', f', t', g', hz', hw', hlocal⟩
    obtain ⟨hd, hs, hf⟩ := triple_coordinates htz hz'
    subst d
    subst s'
    subst f'
    obtain ⟨_hc, ht, hg⟩ := triple_coordinates htw hw'
    subst t'
    subst g'
    exact hlocal
  · intro hlocal
    exact ⟨hz, hw, c, s, f, t, g, htz, htw, hlocal⟩

theorem local_equivalent_base {J M z w c d s f t g : A}
    (h : LocalEquivalent m J M z w)
    (htz : Triple1 m c s f z) (htw : Triple1 m d t g w) : c = d := by
  obtain ⟨_hz, _hw, e, s', f', t', g', hz', hw', _hlocal⟩ := h
  exact (triple_coordinates htz hz').1.trans (triple_coordinates htw hw').1.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The local equivalence relation is an actual HU graph, and its
equivalence laws are derived rather than postulated. -/
theorem hu_local_equivalence (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (hM : HU m M) (HM : MatchingObjectOn m C J F M) :
    ∃ r, HU m r ∧ RelCode m r (LocalEquivalent m J M) ∧
      EquivalenceOn m M r := by
  have L2 := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  have HR : ∃ r, RelCode m r (LocalEquivalent m J M) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨r, hr⟩ := HR
  have hru : HU m r := hu_collection L2.comp L2.uc (by
    intro p hp
    obtain ⟨z, w, hpair, hz, hw, _rest⟩ := (hr p).mp hp
    exact hu_pair L2.comp L2.uc U.1.1.ext1
      (hu_member2 hM hz) (hu_member2 hM hw) hpair)
  refine ⟨r, hru, hr, ?_⟩
  constructor
  · intro z w hzw
    have h := (rel_read finite hr z w).mp hzw
    exact ⟨h.1, h.2.1⟩
  · intro z hz
    exact (rel_read finite hr z z).mpr (local_equivalent_refl HM hz)
  · intro z w hzw
    exact (rel_read finite hr w z).mpr
      (local_equivalent_symm ((rel_read finite hr z w).mp hzw))
  · intro z w v hzw hwv
    exact (rel_read finite hr z v).mpr
      (local_equivalent_trans U L hC1 hJ
        ((rel_read finite hr z w).mp hzw) ((rel_read finite hr w v).mp hwv))

/-- Exact witnesses for the quotient-object stage of F-plus. In particular,
`quotient` describes literal represented class labels, not an external
quotient type or an assumed sheafification object. -/
structure PlusObjectOn (m : Membership A) (C : CatFields A) (J : A)
    (F : PresheafCode A) (M r q p : A) : Prop where
  matching_hu : HU m M
  matching : MatchingObjectOn m C J F M
  relation_hu : HU m r
  relation_exact : RelCode m r (LocalEquivalent m J M)
  equivalence : EquivalenceOn m M r
  object_hu : HU m q
  projection_hu : HU m p
  quotient : QuotientOn m M r q p

/-- Construct the complete HU class object of the plus construction from
the existing site and presheaf data. No Replacement or equivalence axiom
is added; all existence witnesses come from the preceding constructions. -/
theorem hu_plus_object (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J : A} {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) :
    ∃ M r q p, PlusObjectOn m C J F M r q p := by
  obtain ⟨M, hM, HM⟩ := hu_matching_object U hC0 hC1 hJ HF
  obtain ⟨r, hr, HR, E⟩ := hu_local_equivalence U L hC1 hJ hM HM
  obtain ⟨q, p, hq, hp, Q, _surj, _kernel, _factor⟩ := hu_effective_quotient U hM E
  exact ⟨M, r, q, p, ⟨hM, HM, hr, HR, E, hq, hp, Q⟩⟩

/-- The fiber over c, specified by any projected matching triple with
base tag c. The following theorem proves that this tag is unique. -/
def PlusFiber (m : Membership A) (M p c e : A) : Prop :=
  ∃ z s f, m 2 z M ∧ Triple1 m c s f z ∧ Graph2 m p z e

theorem plus_fiber_typed {C : CatFields A} {J M r q p c e : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (H : PlusObjectOn m C J F M r q p) (hc : PlusFiber m M p c e) :
    Ob m C c ∧ m 2 e q := by
  obtain ⟨z, s, f, hz, htz, hpz⟩ := hc
  obtain ⟨d, t, g, htz', hcover, _hmatch⟩ := (H.matching z).mp hz
  have he : c = d := (triple_coordinates htz htz').1
  exact ⟨he.symm ▸ (cover_typed hJ hcover).1,
    (graph_endpoints H.quotient.projection hpz).2⟩

theorem plus_fiber_base_unique (U : UnlimitedTheory m) {C : CatFields A}
    {J M r q p c d e : A} {F : PresheafCode A}
    (H : PlusObjectOn m C J F M r q p)
    (hc : PlusFiber m M p c e) (hd : PlusFiber m M p d e) : c = d := by
  obtain ⟨z, s, f, _hz, htz, hpz⟩ := hc
  obtain ⟨w, t, g, _hw, htw, hpw⟩ := hd
  have hrel : Graph2 m r z w :=
    (quotient_kernel H.equivalence H.quotient z w).mpr ⟨e, hpz, hpw⟩
  exact local_equivalent_base ((rel_read U.1.2.1 H.relation_exact z w).mp hrel) htz htw

/-- Every element of the constructed total plus object has a represented
matching-family witness and belongs to exactly one base-object fiber. -/
theorem plus_fiber_exists_unique (U : UnlimitedTheory m) {C : CatFields A}
    {J M r q p e : A} {F : PresheafCode A}
    (H : PlusObjectOn m C J F M r q p) (he : m 2 e q) :
    ∃! c, PlusFiber m M p c e := by
  obtain ⟨z, hpz⟩ := quotient_surjective H.quotient e he
  have hz : m 2 z M := (graph_endpoints H.quotient.projection hpz).1
  obtain ⟨c, s, f, ht, _hs, _hf⟩ := (H.matching z).mp hz
  have hc : PlusFiber m M p c e := ⟨z, s, f, hz, ht, hpz⟩
  exact ⟨c, hc, fun d hd => plus_fiber_base_unique U H hd hc⟩

/-- The total fiber relation of F-plus is itself one exact HU graph label.
This provides the first represented field of the subsequent plus presheaf. -/
theorem hu_plus_fiber_code (U : UnlimitedTheory m) {C : CatFields A}
    (hC0 : HU m C.objects) {J M r q p : A} {F : PresheafCode A}
    (hJ : TopologyOn m C J) (H : PlusObjectOn m C J F M r q p) :
    ∃ fib, HU m fib ∧ RelCode m fib (PlusFiber m M p) := by
  have L2 := U.1.1.levels 2 le_rfl
  have HF : ∃ fib, RelCode m fib (PlusFiber m M p) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨fib, hfib⟩ := HF
  refine ⟨fib, hu_collection L2.comp L2.uc ?_, hfib⟩
  intro z hz
  obtain ⟨c, e, hpair, hce⟩ := (hfib z).mp hz
  have ht := plus_fiber_typed hJ H hce
  exact hu_pair L2.comp L2.uc U.1.1.ext1
    (hu_member2 hC0 ht.1) (hu_member2 H.object_hu ht.2) hpair

end MLEST.HUInfinity.Sheafification
