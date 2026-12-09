import MLEST.HUInfinity.SheafPlusUniversal

/-!
# The action of plus on represented natural maps

The image of a represented matching family under a represented natural
map is already represented. Sending its literal quotient class to the
class of that image gives an actual HU natural map between the plus
presheaves. All formulas keep varying family graphs at membership one.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

/-- The plus image of a class is the class of the matching-family image. -/
def PlusMap (m : Membership A) (C : CatFields A)
    (n M p N q c e a : A) : Prop :=
  ∃ z s f w g, m 2 z M ∧ Triple1 m c s f z ∧ Graph2 m p z e ∧
    m 2 w N ∧ Triple1 m c s g w ∧ Graph2 m q w a ∧
    ∀ u y, FirstGraph2 m g u y ↔ MappedMatchingRead m C n c f u y

theorem plus_map_typed {C : CatFields A} {n M p N q c e a : A}
    (h : PlusMap m C n M p N q c e a) :
    PlusFiber m M p c e ∧ PlusFiber m N q c a := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, _read⟩ := h
  exact ⟨⟨z, s, f, hz, htz, hpz⟩, w, s, g, hw, htw, hqw⟩

/-- Passing matching families through a fixed represented map preserves
their local equality, with the same covering refinement. -/
theorem local_refinement_map {C : CatFields A} {J n c s f t g f' g' : A}
    (h : LocalRefinement m J c s f t g)
    (readf : ∀ u y, FirstGraph2 m f' u y ↔ MappedMatchingRead m C n c f u y)
    (readg : ∀ u y, FirstGraph2 m g' u y ↔ MappedMatchingRead m C n c g u y) :
    LocalRefinement m J c s f' t g' := by
  obtain ⟨i, hi, his, hit, agree⟩ := h
  refine ⟨i, hi, his, hit, ?_⟩
  intro u y hui
  rw [readf, readg]
  constructor
  · rintro ⟨d, x, hu, hx, hxy⟩
    exact ⟨d, x, hu, (agree u x hui).mp hx, hxy⟩
  · rintro ⟨d, x, hu, hx, hxy⟩
    exact ⟨d, x, hu, (agree u x hui).mpr hx, hxy⟩

theorem plus_map_unique (U : UnlimitedTheory m) {C : CatFields A}
    {J M r obj p N r' obj' q n : A} {F G : PresheafCode A}
    (HF : PlusObjectOn m C J F M r obj p)
    (HG : PlusObjectOn m C J G N r' obj' q)
    {c e a b : A} (ha : PlusMap m C n M p N q c e a)
    (hb : PlusMap m C n M p N q c e b) : a = b := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, read⟩ := ha
  obtain ⟨z', t, f', w', g', hz', htz', hpz', hw', htw', hqw', read'⟩ := hb
  have hlocal := (plus_projection_eq_iff_local U HF hpz hpz' htz htz').mp rfl
  exact (plus_projection_eq_iff_local U HG hqw hqw' htw htw').mpr
    (local_refinement_map hlocal read read')

theorem plus_map_total (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q n : A} {F G : PresheafCode A}
    (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (Hn : NaturalCode m C F G n)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    {c e : A} (he : PlusFiber m M p c e) :
    ∃! a, PlusMap m C n M p N q c e a := by
  obtain ⟨z, s, f, hz, htz, hpz⟩ := he
  obtain ⟨hs, Hf⟩ := matching_object_at HP.matching hz htz
  obtain ⟨g, _hgU, Hg, read⟩ := matching_map_exists U L hC1 HF HG Hn Hf
  obtain ⟨w, htw⟩ := exists_triple U.1.2.1 c s g
  have hw : m 2 w N := (HQ.matching w).mpr ⟨c, s, g, htw, hs, Hg⟩
  obtain ⟨a, ha, _⟩ := HQ.quotient.projection.2 w hw
  have hmap : PlusMap m C n M p N q c e a :=
    ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, ha.2, read⟩
  exact ⟨a, hmap, fun b hb => plus_map_unique U HP HQ hb hmap⟩

/-- The image of any chosen representative computes a specified plus-map
value; this does not require choosing representatives for an entire family. -/
theorem plus_map_representation (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q n : A} {F G : PresheafCode A}
    (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (Hn : NaturalCode m C F G n)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    {c e a z s f : A} (htz : Triple1 m c s f z) (hpz : Graph2 m p z e)
    (ha : PlusMap m C n M p N q c e a) :
    ∃ g w, m 2 w N ∧ Triple1 m c s g w ∧ Graph2 m q w a ∧
      ∀ u y, FirstGraph2 m g u y ↔ MappedMatchingRead m C n c f u y := by
  have hz : m 2 z M := (graph_endpoints HP.quotient.projection hpz).1
  obtain ⟨hs, Hf⟩ := matching_object_at HP.matching hz htz
  obtain ⟨g, _hgU, Hg, read⟩ := matching_map_exists U L hC1 HF HG Hn Hf
  obtain ⟨w, htw⟩ := exists_triple U.1.2.1 c s g
  have hw : m 2 w N := (HQ.matching w).mpr ⟨c, s, g, htw, hs, Hg⟩
  obtain ⟨a', ha', _⟩ := HQ.quotient.projection.2 w hw
  have hmap : PlusMap m C n M p N q c e a' :=
    ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, ha'.2, read⟩
  have haa : a' = a := plus_map_unique U HP HQ hmap ha
  exact ⟨g, w, hw, htw, haa ▸ ha'.2, read⟩

/-- Image matching families commute exactly with restriction. -/
theorem mapped_restriction_read {C : CatFields A} (L : CatLaws m C)
    {n c d u s t f g f' : A} (hu : Hom m C d c u)
    (ht : PullbackSieve m C u s t)
    (readf : ∀ v x, FirstGraph2 m f' v x ↔ RestrictedMatchingRead m C u t f v x)
    (readg : ∀ w y, FirstGraph2 m g w y ↔ MappedMatchingRead m C n c f w y)
    (v y : A) : MappedMatchingRead m C n d f' v y ↔
      RestrictedMatchingRead m C u t g v y := by
  constructor
  · rintro ⟨e, x, hv, hx, hxy⟩
    obtain ⟨hvt, w, hw, hfx⟩ := (readf v x).mp hx
    exact ⟨hvt, w, hw, (readg w y).mpr ⟨e, x, co_hom L hv hu hw, hfx, hxy⟩⟩
  · rintro ⟨hvt, w, hw, hgy⟩
    obtain ⟨e, w', hv, hw', _hws⟩ := (pullback_mem_iff L hu ht v).mp hvt
    have hww : w' = w := co_unique L hw' hw
    subst w'
    obtain ⟨e', x, hwHom, hfx, hxy⟩ := (readg w y).mp hgy
    have hee : e' = e := (hom_ends L hwHom (co_hom L hv hu hw)).1
    subst e'
    exact ⟨e, x, hv, (readf v x).mpr ⟨hvt, w, hw, hfx⟩, hxy⟩

theorem plus_map_natural (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q n : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    {c d u e e' a a' : A} (hu : Hom m C d c u)
    (hee : PlusAct m C M p u e e') (hea : PlusMap m C n M p N q c e a)
    (haa : PlusAct m C N q u a a') : PlusMap m C n M p N q d e' a' := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, read⟩ := hea
  obtain ⟨hs, Hf⟩ := matching_object_at HP.matching hz htz
  have Hg := (matching_object_at HQ.matching hw htw).2
  obtain ⟨t, ht, htcover⟩ := hJ.pullback d c u s hu hs
  obtain ⟨f', _hf'U, Hf', readf'⟩ := matching_restrict_exists U L hC1 HF hu Hf ht
  obtain ⟨g', _hg'U, Hg', readg'⟩ := matching_restrict_exists U L hC1 HG hu Hg ht
  obtain ⟨z', htz'⟩ := exists_triple U.1.2.1 d t f'
  obtain ⟨w', htw'⟩ := exists_triple U.1.2.1 d t g'
  have hz' : m 2 z' M := (HP.matching z').mpr ⟨d, t, f', htz', htcover, Hf'⟩
  have hw' : m 2 w' N := (HQ.matching w').mpr ⟨d, t, g', htw', htcover, Hg'⟩
  obtain ⟨e'', he'', _⟩ := HP.quotient.projection.2 z' hz'
  obtain ⟨a'', ha'', _⟩ := HQ.quotient.projection.2 w' hw'
  have heq : e'' = e' := plus_act_unique U L hJ HP
    (plus_act_of_restriction hu hz htz hz' htz' ht readf' hpz he''.2) hee
  have haq : a'' = a' := plus_act_unique U L hJ HQ
    (plus_act_of_restriction hu hw htw hw' htw' ht readg' hqw ha''.2) haa
  subst e''
  subst a''
  refine ⟨z', t, f', w', g', hz', htz', he''.2, hw', htw', ha''.2, ?_⟩
  intro v y
  exact (readg' v y).trans (mapped_restriction_read L hu ht readf' read v y).symm

theorem plus_map_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q n : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (Hn : NaturalCode m C F G n)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q) :
    NatLaw m C (PlusData m C M p) (PlusData m C N q) (PlusMap m C n M p N q) := by
  constructor
  · intro c e a h
    exact plus_map_typed h
  · intro c e he
    exact plus_map_total U L hC1 HF HG Hn HP HQ he
  · intro c d u e e' a a' hu hee hea haa
    exact plus_map_natural U L hC1 hJ HF HG HP HQ hu hee hea haa

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem hu_plus_map_code (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q n : A} {F G P Q : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (Hn : NaturalCode m C F G n)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    (readP : P.read m = PlusData m C M p) (readQ : Q.read m = PlusData m C N q) :
    ∃ k, NaturalCode m C P Q k ∧
      ∀ c e a, Ter m 2 k c e a ↔ PlusMap m C n M p N q c e a := by
  have L2 := U.1.1.levels 2 le_rfl
  have HK : ∃ k, ExactTer m 2 k (PlusMap m C n M p N q) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨k, hk⟩ := HK
  have hku : HU m k := by
    apply hu_exact_ter L2.comp L2.uc U.1.1.ext1 hk
    intro c e a h
    obtain ⟨he, ha⟩ := plus_map_typed h
    exact ⟨hu_member2 hC0 (plus_fiber_typed hJ HP he).1,
      hu_member2 HP.object_hu (plus_fiber_typed hJ HP he).2,
      hu_member2 HQ.object_hu (plus_fiber_typed hJ HQ ha).2⟩
  have read : ∀ c e a, Ter m 2 k c e a ↔ PlusMap m C n M p N q c e a :=
    ter_read U.1.2.1 hk
  have eq : Ter m 2 k = PlusMap m C n M p N q := by
    funext c e a
    exact propext (read c e a)
  refine ⟨k, ⟨hku, ?_, ?_⟩, read⟩
  · rw [eq]
    exact hk
  · rw [eq, readP, readQ]
    exact plus_map_law U L hC1 hJ HF HG Hn HP HQ

/-- The generic plus map agrees with the represented units. -/
theorem plus_map_on_unit (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C)
    {J M r obj p N q n : A} {F G : PresheafCode A}
    (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (Hn : NaturalCode m C F G n)
    (HP : PlusObjectOn m C J F M r obj p)
    {c x y e a : A} (he : PlusUnit m C F M p c x e)
    (ha : PlusUnit m C G N q c y a) (hxy : Ter m 2 n c x y) :
    PlusMap m C n M p N q c e a := by
  obtain ⟨hfx, s, f, z, hs, readf, hz, htz, hpz⟩ := he
  obtain ⟨hgy, t, g, w, ht, readg, hw, htw, hqw⟩ := ha
  have hst : s = t := maximal_unique U.1.1.ext1 hs ht
  subst t
  have Hf := (matching_object_at HP.matching hz htz).2
  refine ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, ?_⟩
  intro u b
  constructor
  · intro hgb
    obtain ⟨hus, hyb⟩ := (readg u b).mp hgb
    obtain ⟨_huArrow, d, hu⟩ := Hf.sieve.typed u hus
    obtain ⟨x', hxx', _⟩ := HF.law.total d c u x hu hfx
    exact ⟨d, x', hu, (readf u x').mpr ⟨hus, hxx'⟩,
      Hn.law.natural d c u x x' y b hu hxx' hxy hyb⟩
  · rintro ⟨d, x', hu, hfx', hn⟩
    obtain ⟨hus, hxx'⟩ := (readf u x').mp hfx'
    obtain ⟨b', hyb', _⟩ := HG.law.total d c u y hu hgy
    have hnb' := Hn.law.natural d c u x x' y b' hu hxx' hxy hyb'
    have hbb : b' = b := nat_unique Hn.law hnb' hn
    exact (readg u b).mpr ⟨hus, hbb ▸ hyb'⟩

/-- Exact matching-image composition, before taking quotient classes. -/
theorem mapped_matching_comp_read {C : CatFields A} (L : CatLaws m C)
    {n k l c f g : A} (hcomp : CompositeCode m n k l)
    (read : ∀ u y, FirstGraph2 m g u y ↔ MappedMatchingRead m C n c f u y)
    (u z : A) : MappedMatchingRead m C k c g u z ↔
      MappedMatchingRead m C l c f u z := by
  constructor
  · rintro ⟨d, y, hu, hgy, hky⟩
    obtain ⟨d', x, hu', hfx, hn⟩ := (read u y).mp hgy
    have hdd : d' = d := (hom_ends L hu' hu).1
    subst d'
    exact ⟨d, x, hu, hfx, (hcomp d x z).mpr ⟨y, hn, hky⟩⟩
  · rintro ⟨d, x, hu, hfx, hl⟩
    obtain ⟨y, hn, hk⟩ := (hcomp d x z).mp hl
    exact ⟨d, y, hu, (read u y).mpr ⟨d, x, hu, hfx, hn⟩, hk⟩

theorem plus_map_comp (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M p N r' obj' q O r'' obj'' v n k l : A}
    {G B : PresheafCode A} (HG : PresheafOn m C G) (HB : PresheafOn m C B)
    (Hk : NaturalCode m C G B k)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    (HR : PlusObjectOn m C J B O r'' obj'' v)
    (hcomp : CompositeCode m n k l)
    {c e a b : A} (hn : PlusMap m C n M p N q c e a)
    (hk : PlusMap m C k N q O v c a b) : PlusMap m C l M p O v c e b := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, read⟩ := hn
  obtain ⟨hs, Hg⟩ := matching_object_at HQ.matching hw htw
  obtain ⟨h, _hhU, Hh, readh⟩ := matching_map_exists U L hC1 HG HB Hk Hg
  obtain ⟨w', htw'⟩ := exists_triple U.1.2.1 c s h
  have hw' : m 2 w' O := (HR.matching w').mpr ⟨c, s, h, htw', hs, Hh⟩
  obtain ⟨b', hb', _⟩ := HR.quotient.projection.2 w' hw'
  have hk' : PlusMap m C k N q O v c a b' :=
    ⟨w, s, g, w', h, hw, htw, hqw, hw', htw', hb'.2, readh⟩
  have hbb : b' = b := plus_map_unique U HQ HR hk' hk
  subst b'
  exact ⟨z, s, f, w', h, hz, htz, hpz, hw', htw', hb'.2,
    fun u y => (readh u y).trans (mapped_matching_comp_read L hcomp read u y)⟩

theorem plus_map_comp_iff (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q O r'' obj'' v n k l : A}
    {F G B : PresheafCode A} (HF : PresheafOn m C F)
    (HG : PresheafOn m C G) (HB : PresheafOn m C B)
    (Hn : NaturalCode m C F G n) (Hk : NaturalCode m C G B k)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    (HR : PlusObjectOn m C J B O r'' obj'' v)
    (hcomp : CompositeCode m n k l) (c e b : A) :
    PlusMap m C l M p O v c e b ↔
      ∃ a, PlusMap m C n M p N q c e a ∧ PlusMap m C k N q O v c a b := by
  constructor
  · intro hl
    obtain ⟨a, hna, _⟩ := plus_map_total U L hC1 HF HG Hn HP HQ (plus_map_typed hl).1
    obtain ⟨b', hkb', _⟩ := plus_map_total U L hC1 HG HB Hk HQ HR (plus_map_typed hna).2
    have hl' := plus_map_comp U L hC1 HG HB Hk HQ HR hcomp hna hkb'
    have hbb : b' = b := plus_map_unique U HP HR hl' hl
    exact ⟨a, hna, hbb ▸ hkb'⟩
  · rintro ⟨a, hna, hkb⟩
    exact plus_map_comp U L hC1 HG HB Hk HQ HR hcomp hna hkb

theorem plus_map_identity (U : UnlimitedTheory m) {C : CatFields A}
    {J M r obj p n : A} {F : PresheafCode A}
    (HP : PlusObjectOn m C J F M r obj p)
    (hn : ∀ c x y, Ter m 2 n c x y ↔ IdN (F.read m) c x y)
    {c e a : A} (h : PlusMap m C n M p M p c e a) : e = a := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hpw, read⟩ := h
  obtain ⟨hs, Hf⟩ := matching_object_at HP.matching hz htz
  apply (plus_projection_eq_iff_local U HP hpz hpw htz htw).mpr
  refine ⟨s, hs, (fun _ h => h), (fun _ h => h), ?_⟩
  intro u y _hus
  constructor
  · intro hfy
    obtain ⟨_hus', d, hu, hFy⟩ := matching_read_typed Hf hfy
    exact (read u y).mpr ⟨d, y, hu, hfy, (hn d y y).mpr ⟨hFy, rfl⟩⟩
  · intro hgy
    obtain ⟨d, x, _hu, hfx, hxy⟩ := (read u y).mp hgy
    have hxy' : y = x := ((hn d x y).mp hxy).2
    exact hxy'.symm ▸ hfx

/-- Plus preserves pointwise injectivity of represented natural maps. -/
theorem plus_map_injective (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C)
    {J M r obj p N r' obj' q n : A} {F G : PresheafCode A}
    (Hn : NaturalCode m C F G n)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    (hinj : ∀ c x y z, Ter m 2 n c x z → Ter m 2 n c y z → x = y)
    {c e e' a : A} (he : PlusMap m C n M p N q c e a)
    (he' : PlusMap m C n M p N q c e' a) : e = e' := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, read⟩ := he
  obtain ⟨z', t, f', w', g', hz', htz', hpz', hw', htw', hqw', read'⟩ := he'
  have Hf := (matching_object_at HP.matching hz htz).2
  have Hf' := (matching_object_at HP.matching hz' htz').2
  obtain ⟨i, hi, his, hit, agree⟩ :=
    (plus_projection_eq_iff_local U HQ hqw hqw' htw htw').mp rfl
  apply (plus_projection_eq_iff_local U HP hpz hpz' htz htz').mpr
  refine ⟨i, hi, his, hit, ?_⟩
  intro u x hui
  constructor
  · intro hfx
    obtain ⟨_hus, d, hu, hFx⟩ := matching_read_typed Hf hfx
    obtain ⟨y, hny, _⟩ := Hn.law.total d x hFx
    have hgy := (read u y).mpr ⟨d, x, hu, hfx, hny⟩
    obtain ⟨d', x', hu', hfx', hnx'⟩ := (read' u y).mp ((agree u y hui).mp hgy)
    have hdd : d' = d := (hom_ends L hu' hu).1
    subst d'
    have hxx : x' = x := hinj d x' x y hnx' hny
    exact hxx ▸ hfx'
  · intro hfx'
    obtain ⟨_hut, d, hu, hFx⟩ := matching_read_typed Hf' hfx'
    obtain ⟨y, hny, _⟩ := Hn.law.total d x hFx
    have hgy := (read' u y).mpr ⟨d, x, hu, hfx', hny⟩
    obtain ⟨d', x', hu', hfx, hnx'⟩ := (read u y).mp ((agree u y hui).mpr hgy)
    have hdd : d' = d := (hom_ends L hu' hu).1
    subst d'
    have hxx : x' = x := hinj d x' x y hnx' hny
    exact hxx ▸ hfx

/-- Two jointly pointwise injective maps remain jointly injective after
plus. The two local equality witnesses are combined by one cover intersection. -/
theorem plus_map_jointly_injective (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p N r' obj' q O r'' obj'' v n k : A}
    {F G B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    (Hn : NaturalCode m C F G n) (Hk : NaturalCode m C F B k)
    (HP : PlusObjectOn m C J F M r obj p)
    (HQ : PlusObjectOn m C J G N r' obj' q)
    (HR : PlusObjectOn m C J B O r'' obj'' v)
    (hinj : ∀ c x y a b, Ter m 2 n c x a → Ter m 2 n c y a →
      Ter m 2 k c x b → Ter m 2 k c y b → x = y)
    {c e e' a b : A} (he : PlusMap m C n M p N q c e a)
    (he' : PlusMap m C n M p N q c e' a)
    (hk : PlusMap m C k M p O v c e b)
    (hk' : PlusMap m C k M p O v c e' b) : e = e' := by
  obtain ⟨z, s, f, w, g, hz, htz, hpz, hw, htw, hqw, read⟩ := he
  obtain ⟨z', t, f', w', g', hz', htz', hpz', hw', htw', hqw', read'⟩ := he'
  have Hf := (matching_object_at HP.matching hz htz).2
  have Hf' := (matching_object_at HP.matching hz' htz').2
  obtain ⟨h, v₁, hv₁, htv₁, hpv₁, readh⟩ :=
    plus_map_representation U L hC1 HF HB Hk HP HR htz hpz hk
  obtain ⟨h', v₂, hv₂, htv₂, hpv₂, readh'⟩ :=
    plus_map_representation U L hC1 HF HB Hk HP HR htz' hpz' hk'
  obtain ⟨i, hi, his, hit, agree⟩ :=
    (plus_projection_eq_iff_local U HQ hqw hqw' htw htw').mp rfl
  obtain ⟨j, hj, hjs, hjt, agreeh⟩ :=
    (plus_projection_eq_iff_local U HR hpv₁ hpv₂ htv₁ htv₂).mp rfl
  obtain ⟨ij, _hijU, hij, hinter⟩ := cover_common_refinement U L hC1 hJ hi hj
  have hforward : ∀ u x, m 1 u ij → FirstGraph2 m f u x → FirstGraph2 m f' u x := by
    intro u x huij hfx
    obtain ⟨hui, huj⟩ := (hinter u).mp huij
    obtain ⟨_hus, d, hu, hFx⟩ := matching_read_typed Hf hfx
    obtain ⟨y, hfy, _⟩ := Hf'.total u (hit u hui)
    obtain ⟨a, hna, _⟩ := Hn.law.total d x hFx
    have hga := (read u a).mpr ⟨d, x, hu, hfx, hna⟩
    obtain ⟨d', y', hu', hfy', hny⟩ := (read' u a).mp ((agree u a hui).mp hga)
    have hdd : d' = d := (hom_ends L hu' hu).1
    subst d'
    have hyy : y' = y := matching_read_unique Hf' hfy' hfy
    subst y'
    obtain ⟨b, hkb, _⟩ := Hk.law.total d x hFx
    have hhb := (readh u b).mpr ⟨d, x, hu, hfx, hkb⟩
    obtain ⟨d', y', hu', hfy', hky⟩ := (readh' u b).mp ((agreeh u b huj).mp hhb)
    have hdd : d' = d := (hom_ends L hu' hu).1
    subst d'
    have hyy : y' = y := matching_read_unique Hf' hfy' hfy
    subst y'
    have hxy : x = y := hinj d x y a b hna hny hkb hky
    exact hxy.symm ▸ hfy
  apply (plus_projection_eq_iff_local U HP hpz hpz' htz htz').mpr
  refine ⟨ij, hij, fun u hu => his u ((hinter u).mp hu).1,
    fun u hu => hit u ((hinter u).mp hu).1, ?_⟩
  intro u x hui
  constructor
  · exact hforward u x hui
  · intro hfx'
    obtain ⟨y, hfy, _⟩ := Hf.total u (his u ((hinter u).mp hui).1)
    have hfy' := hforward u y hui hfy
    have hxy : x = y := matching_read_unique Hf' hfx' hfy'
    exact hxy.symm ▸ hfy

end MLEST.HUInfinity.Sheafification
