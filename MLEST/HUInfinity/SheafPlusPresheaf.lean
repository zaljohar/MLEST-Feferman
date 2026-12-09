import MLEST.HUInfinity.SheafRestrictions

/-!
# The represented plus presheaf

Verification status is recorded in HU_SHEAFIFICATION_STATUS.md.
The action is given by actual pullback sieves, constructed restriction
graphs, and the represented quotient projection. Its laws are proved from
the category, topology and original presheaf laws. No resulting presheaf
law or sheafification conclusion is assumed.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

theorem matching_object_at {C : CatFields A} {J M c s f z : A}
    {F : PresheafCode A} (HM : MatchingObjectOn m C J F M)
    (hz : m 2 z M) (ht : Triple1 m c s f z) :
    Covers m J c s ∧ Matching m C F c s f := by
  obtain ⟨c', s', f', ht', hcover, hmatch⟩ := (HM z).mp hz
  obtain ⟨hc, hs, hf⟩ := triple_coordinates ht ht'
  subst c'
  subst s'
  subst f'
  exact ⟨hcover, hmatch⟩

/-- Equality in the literal plus quotient is exactly local agreement of
the supplied same-base matching-family representatives. -/
theorem plus_projection_eq_iff_local (U : UnlimitedTheory m)
    {C : CatFields A} {J M r q p c s f t g z w x y : A}
    {F : PresheafCode A} (H : PlusObjectOn m C J F M r q p)
    (hpz : Graph2 m p z x) (hpw : Graph2 m p w y)
    (htz : Triple1 m c s f z) (htw : Triple1 m c t g w) :
    x = y ↔ LocalRefinement m J c s f t g := by
  have hz := (graph_endpoints H.quotient.projection hpz).1
  have hw := (graph_endpoints H.quotient.projection hpw).1
  exact (projection_eq_iff_related U.1.1.ext1 H.equivalence H.quotient hpz hpw).trans
    ((rel_read U.1.2.1 H.relation_exact z w).trans
      (local_equivalent_iff_refinement hz hw htz htw))

/-- A literal action witness uses two actual matching triples and exact
first-read restriction equations. All second-grade containers are fixed. -/
def PlusAct (m : Membership A) (C : CatFields A) (M p u x y : A) : Prop :=
  ∃ c d s f t g z w,
    Hom m C d c u ∧ m 2 z M ∧ Triple1 m c s f z ∧
    m 2 w M ∧ Triple1 m d t g w ∧ PullbackSieve m C u s t ∧
    (∀ v a, FirstGraph2 m g v a ↔ RestrictedMatchingRead m C u t f v a) ∧
    Graph2 m p z x ∧ Graph2 m p w y

def PlusData (m : Membership A) (C : CatFields A) (M p : A) : PData A :=
  ⟨PlusFiber m M p, PlusAct m C M p⟩

theorem plus_act_of_restriction {C : CatFields A}
    {M p c d u s f t g z w x y : A}
    (hu : Hom m C d c u) (hz : m 2 z M) (htz : Triple1 m c s f z)
    (hw : m 2 w M) (htw : Triple1 m d t g w)
    (ht : PullbackSieve m C u s t)
    (read : ∀ v a, FirstGraph2 m g v a ↔ RestrictedMatchingRead m C u t f v a)
    (hpz : Graph2 m p z x) (hpw : Graph2 m p w y) :
    PlusAct m C M p u x y :=
  ⟨c, d, s, f, t, g, z, w, hu, hz, htz, hw, htw, ht, read, hpz, hpw⟩

theorem plus_act_typed {C : CatFields A} {M p u x y : A}
    (h : PlusAct m C M p u x y) :
    ∃ c d, Hom m C c d u ∧ PlusFiber m M p d x ∧ PlusFiber m M p c y := by
  obtain ⟨c, d, s, f, t, g, z, w, hu, hz, htz, hw, htw, _ht, _read, hpz, hpw⟩ := h
  exact ⟨d, c, hu, ⟨z, s, f, hz, htz, hpz⟩, ⟨w, t, g, hw, htw, hpw⟩⟩

/-- The action does not depend on the chosen matching representatives. -/
theorem plus_act_unique (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) {J M r q p : A} {F : PresheafCode A}
    (hJ : TopologyOn m C J) (H : PlusObjectOn m C J F M r q p)
    {u x y y' : A} (h : PlusAct m C M p u x y)
    (h' : PlusAct m C M p u x y') : y = y' := by
  obtain ⟨c, d, s, f, t, g, z, w, hu, hz, htz, hw, htw, ht, read, hpz, hpw⟩ := h
  obtain ⟨c', d', s', f', t', g', z', w', hu', hz', htz', hw', htw', ht', read', hpz', hpw'⟩ := h'
  obtain ⟨hd, hc⟩ := hom_ends L hu' hu
  subst d'
  subst c'
  have hlocal : LocalRefinement m J c s f s' f' :=
    (plus_projection_eq_iff_local U H hpz hpz' htz htz').mp rfl
  have hrestricted := local_refinement_pullback L hJ hu hlocal ht ht' read read'
  exact (plus_projection_eq_iff_local U H hpw hpw' htw htw').mpr hrestricted

/-- Every fiber element has a uniquely determined represented restriction. -/
theorem plus_act_total (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p) {c d u x : A}
    (hu : Hom m C c d u) (hx : PlusFiber m M p d x) :
    ∃! y, PlusAct m C M p u x y := by
  obtain ⟨z, s, f, hz, htz, hpz⟩ := hx
  obtain ⟨hcover, hmatch⟩ := matching_object_at H.matching hz htz
  obtain ⟨t, ht, htcover⟩ := hJ.pullback c d u s hu hcover
  obtain ⟨g, _hgU, hg, read⟩ := matching_restrict_exists U L hC1 HF hu hmatch ht
  obtain ⟨w, htw⟩ := exists_triple U.1.2.1 c t g
  have hw : m 2 w M := (H.matching w).mpr ⟨c, t, g, htw, htcover, hg⟩
  obtain ⟨y, hy, _unique⟩ := H.quotient.projection.2 w hw
  have hact : PlusAct m C M p u x y :=
    plus_act_of_restriction hu hz htz hw htw ht read hpz hy.2
  exact ⟨y, hact, fun y' hy' => plus_act_unique U L hJ H hy' hact⟩

theorem plus_act_identity {C : CatFields A} (L : CatLaws m C)
    {J M r q p c i x : A} {F : PresheafCode A}
    (H : PlusObjectOn m C J F M r q p)
    (hi : Id m C c i) (hx : PlusFiber m M p c x) :
    PlusAct m C M p i x x := by
  obtain ⟨z, s, f, hz, htz, hpz⟩ := hx
  have hmatch := (matching_object_at H.matching hz htz).2
  exact plus_act_of_restriction (ident_hom L hi) hz htz hz htz
    (pullback_identity L hi hmatch.sieve) (restricted_identity_read L hi hmatch) hpz hpz

theorem plus_act_composition (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p) {g f h x y z : A}
    (hgf : Co m C g f h) (hgy : PlusAct m C M p g x y)
    (hfz : PlusAct m C M p f y z) : PlusAct m C M p h x z := by
  obtain ⟨c, b, s, f0, t, f1, z0, z1, hg, hz0, htz0, hz1, htz1,
    ht, read1, hpz0, hpz1⟩ := hgy
  obtain ⟨a, b', hf, hfy, _hfz⟩ := plus_act_typed hfz
  have hy : PlusFiber m M p b y := ⟨z1, t, f1, hz1, htz1, hpz1⟩
  have eqb : b' = b := plus_fiber_base_unique U H hfy hy
  subst b'
  have hmatch0 := (matching_object_at H.matching hz0 htz0).2
  obtain ⟨hcover1, hmatch1⟩ := matching_object_at H.matching hz1 htz1
  obtain ⟨v, hv, hvcover⟩ := hJ.pullback a b f t hf hcover1
  obtain ⟨f2, _hf2U, hmatch2, read2⟩ :=
    matching_restrict_exists U L hC1 HF hf hmatch1 hv
  obtain ⟨z2, htz2⟩ := exists_triple U.1.2.1 a v f2
  have hz2 : m 2 z2 M := (H.matching z2).mpr ⟨a, v, f2, htz2, hvcover, hmatch2⟩
  obtain ⟨z', hpz2, _unique⟩ := H.quotient.projection.2 z2 hz2
  have hfz' : PlusAct m C M p f y z' :=
    plus_act_of_restriction hf hz1 htz1 hz2 htz2 hv read2 hpz1 hpz2.2
  have eqz : z' = z := plus_act_unique U L hJ H hfz' hfz
  subst z'
  exact plus_act_of_restriction (co_hom L hf hg hgf) hz0 htz0 hz2 htz2
    (pullback_composition L hg hf hgf ht hv)
    (restricted_composition_read L hg hf hgf hmatch0 ht hv read1 read2) hpz0 hpz2.2

/-- The actual local-class readout satisfies the full presheaf laws. -/
theorem plus_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p) :
    PshLaw m C (PlusData m C M p) := by
  constructor
  · intro c x hx
    exact (plus_fiber_typed hJ H hx).1
  · intro u x y h
    exact plus_act_typed h
  · intro c d u x hu hx
    exact plus_act_total U L hC1 hJ HF H hu hx
  · intro c i x hi hx
    exact plus_act_identity L H hi hx
  · intro g f h x y z hgf hgy hfz
    exact plus_act_composition U L hC1 hJ HF H hgf hgy hfz

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- The action is represented by one actual HU triple graph. -/
theorem hu_plus_action_code (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F : PresheafCode A} (hJ : TopologyOn m C J)
    (H : PlusObjectOn m C J F M r q p) :
    ∃ act, HU m act ∧ ExactTer m 2 act (PlusAct m C M p) := by
  have L2 := U.1.1.levels 2 le_rfl
  have HA : ∃ act, ExactTer m 2 act (PlusAct m C M p) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨act, hact⟩ := HA
  refine ⟨act, hu_collection L2.comp L2.uc ?_, hact⟩
  intro w hw
  obtain ⟨u, x, y, ht, hxy⟩ := (hact w).mp hw
  obtain ⟨c, d, hu, hx, hy⟩ := plus_act_typed hxy
  exact hu_triple L2.comp L2.uc U.1.1.ext1
    (hu_member2 hC1 (graph_endpoints L.1 hu.1).1)
    (hu_member2 H.object_hu (plus_fiber_typed hJ H hx).2)
    (hu_member2 H.object_hu (plus_fiber_typed hJ H hy).2) ht

/-- Package the actual plus fiber and action codes as a represented HU
presheaf, retaining the exact equality with the class readout. -/
theorem plus_presheaf_from_object (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J M r q p : A} {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (H : PlusObjectOn m C J F M r q p) :
    ∃ G : PresheafCode A, PresheafOn m C G ∧ G.read m = PlusData m C M p := by
  obtain ⟨fib, hfibU, hfib⟩ := hu_plus_fiber_code U hC0 hJ H
  obtain ⟨act, hactU, hact⟩ := hu_plus_action_code U L hC1 hJ H
  let G : PresheafCode A := ⟨fib, act⟩
  have hread : G.read m = PlusData m C M p := readP_eq U.1.2.1 hfib hact
  have HG : PresheafOn m C G := by
    constructor
    · exact hfibU
    · exact hactU
    · change ExactBin m 2 fib (G.read m).fib
      rw [hread]
      exact hfib
    · change ExactTer m 2 act (G.read m).act
      rw [hread]
      exact hact
    · rw [hread]
      exact plus_law U L hC1 hJ HF H
  exact ⟨G, HG, hread⟩

/-- Existence of the represented plus presheaf from the original inputs.
No law of the output presheaf is a premise. -/
theorem hu_plus_presheaf (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J : A} {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) :
    ∃ M r q p, ∃ G : PresheafCode A,
      PlusObjectOn m C J F M r q p ∧ PresheafOn m C G ∧
        G.read m = PlusData m C M p := by
  obtain ⟨M, r, q, p, H⟩ := hu_plus_object U L hC0 hC1 hJ HF
  obtain ⟨G, HG, hread⟩ := plus_presheaf_from_object U L hC0 hC1 hJ HF H
  exact ⟨M, r, q, p, G, H, HG, hread⟩

end MLEST.HUInfinity.Sheafification
