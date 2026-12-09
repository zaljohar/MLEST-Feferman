import MLEST.HUInfinity.SheafAdjunction

/-!
# Actual represented closed sieves

Closure and inverse image are represented by HU labels using the existing
fixed-container comprehension scheme. Varying sieve containers are read
at membership one. This is the direct closed-sieve construction used by
the internal sheaf subobject classifier.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A} {S : HUSite m}

def ClosedSieve (S : HUSite m) (c s : A) : Prop :=
  SieveCondition m S.cat c s ∧ ∀ d u t,
    Hom m S.cat d c u → PullbackSieve m S.cat u s t →
    Covers m S.topology d t → m 1 u s

theorem ClosedSieve.sieve {c s : A} (h : ClosedSieve S c s) :
    SieveOn m S.cat c s := sieveCondition_iff.mp h.1

def CoversArrow (S : HUSite m) (c s u : A) : Prop :=
  ∃ d t, Hom m S.cat d c u ∧ PullbackSieve m S.cat u s t ∧
    Covers m S.topology d t

def SieveClosure (S : HUSite m) (c s r : A) : Prop :=
  ∀ u, m 1 u r ↔ CoversArrow S c s u

theorem coversArrow_of_member {c s u : A} (hs : SieveOn m S.cat c s)
    (hu : m 1 u s) : CoversArrow S c s u := by
  obtain ⟨_ha, d, hud⟩ := hs.typed u hu
  obtain ⟨t, _htu, ht, _hts⟩ :=
    pullback_exists S.theory S.laws S.arrows_hu hud hs
  exact ⟨d, t, hud, ht, maximal_covers S.theory.1.1.ext1 S.topology_laws
    (hom_objs S.laws hud).1 (pullback_maximal_of_member S.laws hud hs hu ht)⟩

theorem coversArrow_pullback {c d e u v w s t : A}
    (hu : Hom m S.cat d c u) (hv : Hom m S.cat e d v)
    (hw : Co m S.cat u v w) (hs : SieveOn m S.cat c s)
    (ht : PullbackSieve m S.cat u s t) :
    CoversArrow S d t v ↔ CoversArrow S c s w := by
  have hwh := co_hom S.laws hv hu hw
  constructor
  · rintro ⟨e', r, hv', hr, hcover⟩
    have he : e' = e := (hom_ends S.laws hv' hv).1
    subst e'
    exact ⟨e, r, hwh, pullback_composite S.laws hu hv hw ht hr, hcover⟩
  · rintro ⟨e', r, hw', hr, hcover⟩
    have he : e' = e := (hom_ends S.laws hw' hwh).1
    subst e'
    obtain ⟨p, _hpu, hp, _hps⟩ := pullback_exists S.theory S.laws S.arrows_hu hv
      (pullback_is_sieve S.laws hu hs ht)
    have hp' := pullback_composite S.laws hu hv hw ht hp
    have eq : p = r := pullback_unique S.theory.1.1.ext1 hp' hr
    exact ⟨e, p, hv, hp, eq.symm ▸ hcover⟩

theorem closed_pullback {c d u s t : A} (hu : Hom m S.cat d c u)
    (hs : ClosedSieve S c s) (ht : PullbackSieve m S.cat u s t) :
    ClosedSieve S d t := by
  refine ⟨sieveCondition_iff.mpr (pullback_is_sieve S.laws hu hs.sieve ht), ?_⟩
  intro e v r hv hr hcover
  obtain ⟨w, hw, hwh⟩ := co_exists S.laws hv hu
  have hws : m 1 w s := hs.2 e w r hwh
    (pullback_composite S.laws hu hv hw ht hr) hcover
  exact (ht v).mpr ⟨e, d, c, w, hv, hu, hw, hws⟩

theorem maximal_closed {c s : A} (hs : MaximalSieve m S.cat c s) :
    ClosedSieve S c s := by
  refine ⟨sieveCondition_iff.mpr (maximal_is_sieve S.laws hs), ?_⟩
  intro d u _t hu _ht _hcover
  exact (hs u).mpr ⟨(graph_endpoints S.laws.1 hu.1).1, hu.2⟩

theorem member_of_pullback_maximal {c d u s t : A}
    (hu : Hom m S.cat d c u) (ht : PullbackSieve m S.cat u s t)
    (hmax : MaximalSieve m S.cat d t) : m 1 u s := by
  obtain ⟨i, hi, hih⟩ := ident_exists S.laws (hom_objs S.laws hu).1
  have hit : m 1 i t := (hmax i).mpr
    ⟨(graph_endpoints S.laws.1 hih.1).1, hih.2⟩
  obtain ⟨e, w, _hie, hw, hws⟩ := (pullback_mem_iff S.laws hu ht i).mp hit
  have eq : w = u := co_unique S.laws hw (co_rightId S.laws hu hi)
  exact eq ▸ hws

theorem pullback_maximal_iff_member {c d u s t : A}
    (hu : Hom m S.cat d c u) (hs : SieveOn m S.cat c s)
    (ht : PullbackSieve m S.cat u s t) :
    MaximalSieve m S.cat d t ↔ m 1 u s :=
  ⟨member_of_pullback_maximal hu ht,
    fun h => pullback_maximal_of_member S.laws hu hs h ht⟩

theorem closure_is_sieve {c s r : A} (hs : SieveOn m S.cat c s)
    (hr : SieveClosure S c s r) : SieveOn m S.cat c r := by
  constructor
  · intro u hur
    obtain ⟨d, t, hu, _ht, _hcover⟩ := (hr u).mp hur
    exact ⟨(graph_endpoints S.laws.1 hu.1).1, d, hu⟩
  · intro d e u v w hu hv hw hur
    obtain ⟨d', t, hu', ht, hcover⟩ := (hr u).mp hur
    have he : d' = d := (hom_ends S.laws hu' hu).1
    subst d'
    obtain ⟨p, hp, hpcover⟩ := S.topology_laws.pullback e d v t hv hcover
    exact (hr w).mpr ⟨e, p, co_hom S.laws hv hu hw,
      pullback_composite S.laws hu hv hw ht hp, hpcover⟩

theorem closure_contains {c s r : A} (hs : SieveOn m S.cat c s)
    (hr : SieveClosure S c s r) : Sub m 1 s r :=
  fun u hu => (hr u).mpr (coversArrow_of_member hs hu)

theorem closure_closed {c s r : A} (hs : SieveOn m S.cat c s)
    (hr : SieveClosure S c s r) : ClosedSieve S c r := by
  refine ⟨sieveCondition_iff.mpr (closure_is_sieve hs hr), ?_⟩
  intro d u b hu hb hbcover
  obtain ⟨t, _htu, ht, hts⟩ := pullback_exists S.theory S.laws S.arrows_hu hu hs
  have htcover : Covers m S.topology d t := by
    apply S.topology_laws.local_character d b t hbcover hts
    intro e v hv hvb
    obtain ⟨e', w, hv', hw, hwr⟩ := (pullback_mem_iff S.laws hu hb v).mp hvb
    have he : e' = e := (hom_ends S.laws hv' hv).1
    subst e'
    have hcov : CoversArrow S d t v :=
      (coversArrow_pullback hu hv hw hs ht).mpr ((hr w).mp hwr)
    obtain ⟨e', p, hv', hp, hpcover⟩ := hcov
    have he : e' = e := (hom_ends S.laws hv' hv).1
    subst e'
    exact ⟨p, hp, hpcover⟩
  exact (hr u).mpr ⟨d, t, hu, ht, htcover⟩

theorem closure_exists {c s : A} (hs : SieveOn m S.cat c s) :
    ∃ r, HU m r ∧ SieveClosure S c s r ∧ ClosedSieve S c r := by
  obtain ⟨r, hru, hr⟩ := first_represent_arrow_subset S.theory S.arrows_hu
    (P := CoversArrow S c s) (by fo_fixed) (by
      rintro u ⟨d, t, hu, _ht, _hcover⟩
      exact (graph_endpoints S.laws.1 hu.1).1)
  exact ⟨r, hru, hr, closure_closed hs hr⟩

theorem closed_closure_eq {c s r : A} (hs : ClosedSieve S c s)
    (hr : SieveClosure S c s r) : r = s := by
  apply S.theory.1.1.ext1
  intro u
  constructor
  · intro hur
    obtain ⟨d, t, hu, ht, hcover⟩ := (hr u).mp hur
    exact hs.2 d u t hu ht hcover
  · exact closure_contains hs.sieve hr u

theorem closed_self_closure {c s : A} (hs : ClosedSieve S c s) :
    SieveClosure S c s s := by
  intro u
  constructor
  · exact coversArrow_of_member hs.sieve
  · rintro ⟨d, t, hu, ht, hcover⟩
    exact hs.2 d u t hu ht hcover

theorem closure_pullback {c d u s t r p : A}
    (hu : Hom m S.cat d c u) (hs : SieveOn m S.cat c s)
    (ht : PullbackSieve m S.cat u s t)
    (hr : SieveClosure S c s r) (hp : SieveClosure S d t p) :
    PullbackSieve m S.cat u r p := by
  intro v
  constructor
  · intro hvp
    obtain ⟨e, b, hv, hb, hbcover⟩ := (hp v).mp hvp
    obtain ⟨w, hw, _hwh⟩ := co_exists S.laws hv hu
    have hwr := (hr w).mpr
      ((coversArrow_pullback hu hv hw hs ht).mp ⟨e, b, hv, hb, hbcover⟩)
    exact ⟨e, d, c, w, hv, hu, hw, hwr⟩
  · rintro ⟨e, d', c', w, hv, hu', hw, hwr⟩
    obtain ⟨hd, hc⟩ := hom_ends S.laws hu' hu
    subst d'
    subst c'
    exact (hp v).mpr ((coversArrow_pullback hu hv hw hs ht).mpr ((hr w).mp hwr))

/-- Closed represented sieves are determined locally on a covering sieve. -/
theorem closed_le_of_local {c s t cover : A} (hs : ClosedSieve S c s)
    (ht : ClosedSieve S c t) (hcover : Covers m S.topology c cover)
    (hlocal : ∀ u, m 1 u cover → m 1 u s → m 1 u t) : Sub m 1 s t := by
  intro u hus
  obtain ⟨_ha, d, hu⟩ := hs.sieve.typed u hus
  obtain ⟨b, hb, hbcover⟩ := S.topology_laws.pullback d c u cover hu hcover
  obtain ⟨p, _hpu, hp, hps⟩ :=
    pullback_exists S.theory S.laws S.arrows_hu hu ht.sieve
  have hbp : Sub m 1 b p := by
    intro v hvb
    obtain ⟨e, w, hv, hw, hwcover⟩ := (pullback_mem_iff S.laws hu hb v).mp hvb
    have hws : m 1 w s := hs.sieve.downward d e u v w hu hv hw hus
    exact (hp v).mpr ⟨e, d, c, w, hv, hu, hw, hlocal w hwcover hws⟩
  exact ht.2 d u p hu hp
    (cover_upward S.theory S.laws S.arrows_hu S.topology_laws hbcover hps hbp)

theorem closed_eq_of_local {c s t cover : A} (hs : ClosedSieve S c s)
    (ht : ClosedSieve S c t) (hcover : Covers m S.topology c cover)
    (hlocal : ∀ u, m 1 u cover → (m 1 u s ↔ m 1 u t)) : s = t := by
  apply S.theory.1.1.ext1
  intro u
  exact ⟨closed_le_of_local hs ht hcover (fun v hv => (hlocal v hv).mp) u,
    closed_le_of_local ht hs hcover (fun v hv => (hlocal v hv).mpr) u⟩

end MLEST.HUInfinity.Sheafification
