import MLEST.HUInfinity.SheafPlusPresheaf

/-!
# Separation of the represented plus presheaf

Verification scope is recorded in `HU_SHEAFIFICATION_STATUS.md`.
The equality sieve is an actual HU label. Local character proves that it
covers whenever the two classes have equal restrictions on a cover. No
simultaneous choice of local representatives or covering refinements is
used, and separatedness is a conclusion rather than a premise.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

/-- The represented subsieve where two matching graphs have equal values. -/
def AgreementSieveOn (m : Membership A) (s f t g i : A) : Prop :=
  ∀ u, m 1 u i ↔ m 1 u s ∧ m 1 u t ∧
    ∀ x, FirstGraph2 m f u x ↔ FirstGraph2 m g u x

theorem agreement_sieve_law {C : CatFields A} (L : CatLaws m C)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c s f t g i : A} (hf : Matching m C F c s f)
    (hg : Matching m C F c t g) (hi : AgreementSieveOn m s f t g i) :
    SieveOn m C c i := by
  constructor
  · intro u hu
    exact hf.sieve.typed u ((hi u).mp hu).1
  · intro d e u v w hu hv hw hui
    obtain ⟨hus, hut, agree⟩ := (hi u).mp hui
    have hws : m 1 w s := hf.sieve.downward d e u v w hu hv hw hus
    have hwt : m 1 w t := hg.sieve.downward d e u v w hu hv hw hut
    obtain ⟨x, hfx, _⟩ := hf.total u hus
    have hgx : FirstGraph2 m g u x := (agree x).mp hfx
    have hxd : (F.read m).fib d x := (matching_read_at L hf hu hfx).2
    obtain ⟨z, hz, _⟩ := HF.law.total e d v x hv hxd
    have hfz : FirstGraph2 m f w z := hf.compatible d e u v w x z hu hv hw hus hfx hz
    have hgz : FirstGraph2 m g w z := hg.compatible d e u v w x z hu hv hw hut hgx hz
    apply (hi w).mpr
    refine ⟨hws, hwt, ?_⟩
    intro y
    constructor
    · intro hfy
      have he : y = z := matching_read_unique hf hfy hfz
      exact he.symm ▸ hgz
    · intro hgy
      have he : y = z := matching_read_unique hg hgy hgz
      exact he.symm ▸ hfz

theorem agreement_sieve_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c s f t g : A} (hf : Matching m C F c s f) (hg : Matching m C F c t g) :
    ∃ i, HU m i ∧ AgreementSieveOn m s f t g i ∧ SieveOn m C c i := by
  obtain ⟨i, hiU, hi⟩ := first_represent_arrow_subset U hC1
    (P := fun u => m 1 u s ∧ m 1 u t ∧
      ∀ x, FirstGraph2 m f u x ↔ FirstGraph2 m g u x)
    (by fo_fixed) (fun u h => (hf.sieve.typed u h.1).1)
  exact ⟨i, hiU, hi, agreement_sieve_law L HF hf hg hi⟩

theorem agreement_cover_refines {J c s f t g i : A}
    (hi : AgreementSieveOn m s f t g i) (hc : Covers m J c i) :
    LocalRefinement m J c s f t g :=
  ⟨i, hc, fun u hu => ((hi u).mp hu).1,
    fun u hu => ((hi u).mp hu).2.1,
    fun u x hu => ((hi u).mp hu).2.2 x⟩

theorem local_refinement_agreement_covers (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J : A} (hJ : TopologyOn m C J)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c s f t g i : A} (hf : Matching m C F c s f) (hg : Matching m C F c t g)
    (hi : AgreementSieveOn m s f t g i)
    (hlocal : LocalRefinement m J c s f t g) : Covers m J c i := by
  obtain ⟨v, hv, hvs, hvt, agree⟩ := hlocal
  apply cover_upward U L hC1 hJ hv (agreement_sieve_law L HF hf hg hi)
  intro u hu
  exact (hi u).mpr ⟨hvs u hu, hvt u hu, fun x => agree u x hu⟩

/-- Pointwise local agreement of the restricted matching families makes
the original equality sieve covering. The witnesses are used separately
for each arrow; they are never assembled by an external choice function. -/
theorem agreement_sieve_local_character (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J : A} (hJ : TopologyOn m C J)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c s f t g i cover : A} (hf : Matching m C F c s f)
    (hg : Matching m C F c t g) (hi : AgreementSieveOn m s f t g i)
    (hcover : Covers m J c cover)
    (hlocal : ∀ d u, Hom m C d c u → m 1 u cover →
      ∃ s' f' t' g', PullbackSieve m C u s s' ∧ PullbackSieve m C u t t' ∧
        (∀ v x, FirstGraph2 m f' v x ↔ RestrictedMatchingRead m C u s' f v x) ∧
        (∀ v x, FirstGraph2 m g' v x ↔ RestrictedMatchingRead m C u t' g v x) ∧
        LocalRefinement m J d s' f' t' g') : Covers m J c i := by
  have hisieve := agreement_sieve_law L HF hf hg hi
  apply hJ.local_character c cover i hcover hisieve
  intro d u hu huc
  obtain ⟨s', f', t', g', hs', ht', readf, readg, j, hj, hjs, hjt, agree⟩ :=
    hlocal d u hu huc
  obtain ⟨v, _hvU, hv, hvsieve⟩ := pullback_exists U L hC1 hu hisieve
  have hjv : Sub m 1 j v := by
    intro a haj
    obtain ⟨e, w, ha, hw, hws⟩ := (pullback_mem_iff L hu hs' a).mp (hjs a haj)
    obtain ⟨e', w', _ha', hw', hwt⟩ := (pullback_mem_iff L hu ht' a).mp (hjt a haj)
    have hew : w' = w := co_unique L hw' hw
    subst w'
    have hagree : ∀ x, FirstGraph2 m f w x ↔ FirstGraph2 m g w x := by
      intro x
      constructor
      · intro hfx
        have hf' : FirstGraph2 m f' a x := (readf a x).mpr ⟨hjs a haj, w, hw, hfx⟩
        have hg' : FirstGraph2 m g' a x := (agree a x haj).mp hf'
        obtain ⟨_hat, k, hk, hgx⟩ := (readg a x).mp hg'
        have hek : k = w := co_unique L hk hw
        exact hek ▸ hgx
      · intro hgx
        have hg' : FirstGraph2 m g' a x := (readg a x).mpr ⟨hjt a haj, w, hw, hgx⟩
        have hf' : FirstGraph2 m f' a x := (agree a x haj).mpr hg'
        obtain ⟨_has, k, hk, hfx⟩ := (readf a x).mp hf'
        have hek : k = w := co_unique L hk hw
        exact hek ▸ hfx
    exact (pullback_mem_iff L hu hv a).mpr
      ⟨e, w, ha, hw, (hi w).mpr ⟨hws, hwt, hagree⟩⟩
  exact ⟨v, hv, cover_upward U L hC1 hJ hj hvsieve hjv⟩

/-- Two represented plus classes that have the same restrictions on a
cover are the same literal quotient-class label. -/
theorem plus_local_equality (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    {c cover x y : A} (hcover : Covers m J c cover)
    (hx : PlusFiber m M p c x) (hy : PlusFiber m M p c y)
    (he : ∀ d u, Hom m C d c u → m 1 u cover →
      ∃ a, PlusAct m C M p u x a ∧ PlusAct m C M p u y a) : x = y := by
  obtain ⟨z, s, f, hz, htz, hpz⟩ := hx
  obtain ⟨w, t, g, hw, htw, hpw⟩ := hy
  obtain ⟨hscover, hf⟩ := matching_object_at H.matching hz htz
  obtain ⟨htcover, hg⟩ := matching_object_at H.matching hw htw
  obtain ⟨i, _hiU, hi, _hisieve⟩ := agreement_sieve_exists U L hC1 HF hf hg
  have hicover : Covers m J c i := by
    apply agreement_sieve_local_character U L hC1 hJ HF hf hg hi hcover
    intro d u hu huc
    obtain ⟨a, hxa, hya⟩ := he d u hu huc
    obtain ⟨s', hs', hscover'⟩ := hJ.pullback d c u s hu hscover
    obtain ⟨f', _hfU, hfmatch', readf⟩ := matching_restrict_exists U L hC1 HF hu hf hs'
    obtain ⟨z', htz'⟩ := exists_triple U.1.2.1 d s' f'
    have hz' : m 2 z' M := (H.matching z').mpr ⟨d, s', f', htz', hscover', hfmatch'⟩
    obtain ⟨a', ha', _⟩ := H.quotient.projection.2 z' hz'
    have hxa' : PlusAct m C M p u x a' :=
      plus_act_of_restriction hu hz htz hz' htz' hs' readf hpz ha'.2
    have eqa' : a' = a := plus_act_unique U L hJ H hxa' hxa
    obtain ⟨t', ht', htcover'⟩ := hJ.pullback d c u t hu htcover
    obtain ⟨g', _hgU, hgmatch', readg⟩ := matching_restrict_exists U L hC1 HF hu hg ht'
    obtain ⟨w', htw'⟩ := exists_triple U.1.2.1 d t' g'
    have hw' : m 2 w' M := (H.matching w').mpr ⟨d, t', g', htw', htcover', hgmatch'⟩
    obtain ⟨b', hb', _⟩ := H.quotient.projection.2 w' hw'
    have hyb' : PlusAct m C M p u y b' :=
      plus_act_of_restriction hu hw htw hw' htw' ht' readg hpw hb'.2
    have eqb' : b' = a := plus_act_unique U L hJ H hyb' hya
    have hab : a' = b' := eqa'.trans eqb'.symm
    exact ⟨s', f', t', g', hs', ht', readf, readg,
      (plus_projection_eq_iff_local U H ha'.2 hb'.2 htz' htw').mp hab⟩
  exact (plus_projection_eq_iff_local U H hpz hpw htz htw).mpr
    (agreement_cover_refines hi hicover)

/-- The actual coded plus presheaf satisfies the separatedness condition
for every represented covering matching family. -/
theorem plus_isSeparated (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p) : IsSeparated m C J G := by
  intro c cover n hcover hn x y hx hy
  have hxf : PlusFiber m M p c x := by
    have h := hx.1
    rw [hread] at h
    exact h
  have hyf : PlusFiber m M p c y := by
    have h := hy.1
    rw [hread] at h
    exact h
  apply plus_local_equality U L hC1 hJ HF H hcover hxf hyf
  intro d u _hu huc
  obtain ⟨a, ha, _⟩ := hn.total u huc
  have hxa := hx.2 u a huc ha
  have hya := hy.2 u a huc ha
  rw [hread] at hxa hya
  exact ⟨a, hxa, hya⟩

end MLEST.HUInfinity.Sheafification
