import MLEST.HUInfinity.SheafClosedSieves

/-!
# The represented HU sheaf of closed sieves

The fiber at an object consists of the actual labels of closed sieves.
Restriction is represented pullback. Its sheaf proof constructs one
bounded sieve of locally true arrows and takes its represented closure.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A} {S : HUSite m}

def ClosedSievesData (S : HUSite m) : PData A where
  fib c s := Ob m S.cat c ∧ ClosedSieve S c s
  act u s t := ∃ d c, Hom m S.cat d c u ∧ ClosedSieve S c s ∧
    PullbackSieve m S.cat u s t

theorem closedSieves_law (S : HUSite m) : PshLaw m S.cat (ClosedSievesData S) := by
  constructor
  · intro c s hs
    exact hs.1
  · rintro u s t ⟨d, c, hu, hs, ht⟩
    exact ⟨d, c, hu, ⟨(hom_objs S.laws hu).2, hs⟩,
      ⟨(hom_objs S.laws hu).1, closed_pullback hu hs ht⟩⟩
  · intro d c u s hu hs
    obtain ⟨t, _htu, ht, _hts⟩ :=
      pullback_exists S.theory S.laws S.arrows_hu hu hs.2.sieve
    refine ⟨t, ⟨d, c, hu, hs.2, ht⟩, ?_⟩
    rintro t' ⟨d', c', _hu', _hs', ht'⟩
    exact pullback_unique S.theory.1.1.ext1 ht' ht
  · intro c i s hi hs
    exact ⟨c, c, ident_hom S.laws hi, hs.2, pullback_identity S.laws hi hs.2.sieve⟩
  · rintro g f h s t p hgf ⟨b, c, hg, hs, ht⟩ ⟨a, b', hf, _htclosed, hp⟩
    obtain ⟨b'', hft, hgs⟩ := (co_exact S.laws hgf).1.2.2
    have hb : b' = b := (graph_functional S.laws.2.1 hf.2 hft).trans
      (graph_functional S.laws.1 hg.1 hgs).symm
    subst b'
    exact ⟨a, c, co_hom S.laws hf hg hgf, hs,
      pullback_composite S.laws hg hf hgf ht hp⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem hu_closed_sieves_presheaf (S : HUSite m) :
    ∃ F : PresheafCode A, PresheafOn m S.cat F ∧ F.read m = ClosedSievesData S := by
  have L2 := S.theory.1.1.levels 2 le_rfl
  have HB : ∃ b, ExactBin m 2 b (ClosedSievesData S).fib := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    fo_fixed
  have HA : ∃ a, ExactTer m 2 a (ClosedSievesData S).act := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨b, hb⟩ := HB
  obtain ⟨a, ha⟩ := HA
  have hbu : HU m b := by
    apply hu_exact_bin L2.comp L2.uc S.theory.1.1.ext1 hb
    rintro c s ⟨hc, hs⟩
    exact ⟨hu_member2 S.objects_hu hc,
      sieve_hu L2.comp L2.uc S.theory.1.1.ext1 S.arrows_hu hs.sieve⟩
  have hau : HU m a := by
    apply hu_exact_ter L2.comp L2.uc S.theory.1.1.ext1 ha
    rintro u s t ⟨d, c, hu, hs, ht⟩
    exact ⟨hu_member2 S.arrows_hu (graph_endpoints S.laws.1 hu.1).1,
      sieve_hu L2.comp L2.uc S.theory.1.1.ext1 S.arrows_hu hs.sieve,
      sieve_hu L2.comp L2.uc S.theory.1.1.ext1 S.arrows_hu
        (pullback_is_sieve S.laws hu hs.sieve ht)⟩
  let F : PresheafCode A := ⟨b, a⟩
  have hread : F.read m = ClosedSievesData S := readP_eq S.theory.1.2.1 hb ha
  refine ⟨F, ⟨hbu, hau, ?_, ?_, ?_⟩, hread⟩
  · change ExactBin m 2 b (F.read m).fib
    rw [hread]
    exact hb
  · change ExactTer m 2 a (F.read m).act
    rw [hread]
    exact ha
  · rw [hread]
    exact closedSieves_law S

theorem omega_act_pullback {F : PresheafCode A}
    (hread : F.read m = ClosedSievesData S) {c d u s t : A}
    (hu : Hom m S.cat d c u) (hact : (F.read m).act u s t) :
    ClosedSieve S c s ∧ PullbackSieve m S.cat u s t := by
  rw [hread] at hact
  obtain ⟨d', c', hu', hs, ht⟩ := hact
  obtain ⟨hd, hc⟩ := hom_ends S.laws hu' hu
  subst d'
  subst c'
  exact ⟨hs, ht⟩

theorem omega_act_of_pullback {F : PresheafCode A}
    (hread : F.read m = ClosedSievesData S) {c d u s t : A}
    (hu : Hom m S.cat d c u) (hs : ClosedSieve S c s)
    (ht : PullbackSieve m S.cat u s t) : (F.read m).act u s t := by
  rw [hread]
  exact ⟨d, c, hu, hs, ht⟩

theorem omega_isSeparated {F : PresheafCode A}
    (hread : F.read m = ClosedSievesData S) : IsSeparated m S.cat S.topology F := by
  intro c cover n hcover hn s t hs ht
  have hsf := hs.1
  have htf := ht.1
  rw [hread] at hsf htf
  apply closed_eq_of_local hsf.2 htf.2 hcover
  intro u huc
  obtain ⟨_ha, d, hu⟩ := hn.sieve.typed u huc
  obtain ⟨r, hr, _unique⟩ := hn.total u huc
  have hsr := (omega_act_pullback hread hu (hs.2 u r huc hr)).2
  have htr := (omega_act_pullback hread hu (ht.2 u r huc hr)).2
  exact (pullback_maximal_iff_member hu hsf.2.sieve hsr).symm.trans
    (pullback_maximal_iff_member hu htf.2.sieve htr)

/-- The sieve where the given local truth values are already maximal. -/
def MatchingTruth (S : HUSite m) (c cover n u : A) : Prop :=
  m 1 u cover ∧ ∃ d r, Hom m S.cat d c u ∧ FirstGraph2 m n u r ∧
    MaximalSieve m S.cat d r

theorem matchingTruth_sieve {F : PresheafCode A}
    (hread : F.read m = ClosedSievesData S) {c cover n t : A}
    (hn : Matching m S.cat F c cover n)
    (ht : Rep m 1 t (MatchingTruth S c cover n)) : SieveOn m S.cat c t := by
  constructor
  · intro u hut
    exact hn.sieve.typed u ((ht u).mp hut).1
  · intro d e u v w hu hv hw hut
    obtain ⟨huc, d', r, hu', hnr, hrmax⟩ := (ht u).mp hut
    have hd : d' = d := (hom_ends S.laws hu' hu).1
    subst d'
    have hrf := (matching_read_at S.laws hn hu hnr).2
    rw [hread] at hrf
    obtain ⟨p, _hpu, hp, _hps⟩ :=
      pullback_exists S.theory S.laws S.arrows_hu hv hrf.2.sieve
    have hvr : m 1 v r := (hrmax v).mpr
      ⟨(graph_endpoints S.laws.1 hv.1).1, hv.2⟩
    have hpmax := pullback_maximal_of_member S.laws hv hrf.2.sieve hvr hp
    have hnwp := hn.compatible d e u v w r p hu hv hw huc hnr
      (omega_act_of_pullback hread hv hrf.2 hp)
    exact (ht w).mpr ⟨hn.sieve.downward d e u v w hu hv hw huc,
      e, p, co_hom S.laws hv hu hw, hnwp, hpmax⟩

theorem matchingTruth_pullback {F : PresheafCode A}
    (hread : F.read m = ClosedSievesData S) {c d u cover n t r : A}
    (hn : Matching m S.cat F c cover n)
    (ht : Rep m 1 t (MatchingTruth S c cover n))
    (hu : Hom m S.cat d c u) (hur : FirstGraph2 m n u r) :
    PullbackSieve m S.cat u t r := by
  obtain ⟨huc, hrf⟩ := matching_read_at S.laws hn hu hur
  rw [hread] at hrf
  intro v
  constructor
  · intro hvr
    obtain ⟨_ha, e, hv⟩ := hrf.2.sieve.typed v hvr
    obtain ⟨w, hw, hwh⟩ := co_exists S.laws hv hu
    obtain ⟨p, _hpu, hp, _hps⟩ :=
      pullback_exists S.theory S.laws S.arrows_hu hv hrf.2.sieve
    have hpmax := pullback_maximal_of_member S.laws hv hrf.2.sieve hvr hp
    have hnwp := hn.compatible d e u v w r p hu hv hw huc hur
      (omega_act_of_pullback hread hv hrf.2 hp)
    exact ⟨e, d, c, w, hv, hu, hw, (ht w).mpr
      ⟨hn.sieve.downward d e u v w hu hv hw huc, e, p, hwh, hnwp, hpmax⟩⟩
  · rintro ⟨e, d', c', w, hv, hu', hw, hwt⟩
    obtain ⟨hd, hc⟩ := hom_ends S.laws hu' hu
    subst d'
    subst c'
    obtain ⟨_hwc, e', p, hw', hnwp, hpmax⟩ := (ht w).mp hwt
    have he : e' = e := (hom_ends S.laws hw' (co_hom S.laws hv hu hw)).1
    subst e'
    obtain ⟨p', _hpu, hp', _hps⟩ :=
      pullback_exists S.theory S.laws S.arrows_hu hv hrf.2.sieve
    have hnwp' := hn.compatible d e u v w r p' hu hv hw huc hur
      (omega_act_of_pullback hread hv hrf.2 hp')
    have eq : p' = p := matching_read_unique hn hnwp' hnwp
    subst p'
    exact member_of_pullback_maximal hv hp' hpmax

theorem omega_isSheaf {F : PresheafCode A}
    (hread : F.read m = ClosedSievesData S) : IsSheaf m S.cat S.topology F := by
  intro c cover n hcover hn
  obtain ⟨t, _htu, ht⟩ := first_represent_arrow_subset S.theory S.arrows_hu
    (P := MatchingTruth S c cover n) (by fo_fixed)
    (fun u h => (hn.sieve.typed u h.1).1)
  have hts := matchingTruth_sieve hread hn ht
  obtain ⟨r, _hru, hr, hrclosed⟩ := closure_exists hts
  have ham : Amalgamates m S.cat F c cover n r := by
    refine ⟨?_, ?_⟩
    · rw [hread]
      exact ⟨(cover_typed S.topology_laws hcover).1, hrclosed⟩
    · intro u s huc hus
      obtain ⟨_ha, d, hu⟩ := hn.sieve.typed u huc
      have hsf := (matching_read_at S.laws hn hu hus).2
      rw [hread] at hsf
      have hp := matchingTruth_pullback hread hn ht hu hus
      exact omega_act_of_pullback hread hu hrclosed
        (closure_pullback hu hts hp hr (closed_self_closure hsf.2))
  exact ⟨r, ham, fun s hs => omega_isSeparated hread c cover n hcover hn s r hs ham⟩

noncomputable def omegaPresheaf (S : HUSite m) : HUPresheaf S :=
  ⟨Classical.choose (hu_closed_sieves_presheaf S),
    (Classical.choose_spec (hu_closed_sieves_presheaf S)).1⟩

theorem omega_read (S : HUSite m) :
    (omegaPresheaf S).code.read m = ClosedSievesData S :=
  (Classical.choose_spec (hu_closed_sieves_presheaf S)).2

/-- The classifier's truth-value object is an actual represented HU sheaf. -/
noncomputable def omegaSheaf (S : HUSite m) : HUSheaf S :=
  ⟨omegaPresheaf S, omega_isSheaf (omega_read S)⟩

end MLEST.HUInfinity.Sheafification
