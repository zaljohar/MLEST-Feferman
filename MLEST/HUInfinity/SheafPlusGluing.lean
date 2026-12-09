import MLEST.HUInfinity.SheafPlusSeparation
import MLEST.HUInfinity.SheafPlusUnit

/-!
# Gluing for the plus construction of a separated presheaf

Verification scope is recorded in `HU_SHEAFIFICATION_STATUS.md`.
The proof constructs the sieve on which the given matching family lies
in the unit image. Local character makes this sieve covering, and unit
injectivity makes the graph of its inverse values a matching family.
No simultaneous choice of representatives or covering refinements is used.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

/-- The sieve on which a represented plus-valued matching family has
values in the image of the actual plus unit. -/
def UnitImageSieveOn (m : Membership A) (C : CatFields A)
    (F : PresheafCode A) (M p c cover n i : A) : Prop :=
  ∀ u, m 1 u i ↔ m 1 u cover ∧ ∃ d a x,
    Hom m C d c u ∧ FirstGraph2 m n u a ∧ PlusUnit m C F M p d x a

theorem unit_image_sieve_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p)
    {c cover n i : A} (hn : Matching m C G c cover n)
    (hi : UnitImageSieveOn m C F M p c cover n i) : SieveOn m C c i := by
  constructor
  · intro u hui
    exact hn.sieve.typed u ((hi u).mp hui).1
  · intro d e u v w hu hv hw hui
    obtain ⟨hus, d', a, x, hu', hna, hunit⟩ := (hi u).mp hui
    have hed : d' = d := (hom_ends L hu' hu).1
    subst d'
    obtain ⟨y, hxy, _⟩ := HF.law.total e d v x hv hunit.1
    obtain ⟨b, hab, _⟩ := plus_act_total U L hC1 hJ HF H hv (plus_unit_typed hunit).2
    have habG : (G.read m).act v a b := by rw [hread]; exact hab
    have hnb : FirstGraph2 m n w b :=
      hn.compatible d e u v w a b hu hv hw hus hna habG
    have hyunit : PlusUnit m C F M p e y b :=
      plus_unit_natural U L hC1 hJ HF H hv hxy hunit hab
    exact (hi w).mpr ⟨hn.sieve.downward d e u v w hu hv hw hus,
      e, b, y, co_hom L hv hu hw, hnb, hyunit⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem unit_image_sieve_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p)
    {c cover n : A} (hn : Matching m C G c cover n) :
    ∃ i, HU m i ∧ UnitImageSieveOn m C F M p c cover n i ∧ SieveOn m C c i := by
  obtain ⟨i, hiU, hi⟩ := first_represent_arrow_subset U hC1
    (P := fun u => m 1 u cover ∧ ∃ d a x,
      Hom m C d c u ∧ FirstGraph2 m n u a ∧ PlusUnit m C F M p d x a)
    (by fo_fixed) (fun u h => (hn.sieve.typed u h.1).1)
  exact ⟨i, hiU, hi, unit_image_sieve_law U L hC1 hJ HF H hread hn hi⟩

/-- Every member of a covering matching family has, pointwise, a
covering sieve of restrictions lying in the unit image. -/
theorem unit_image_sieve_covers (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p)
    {c cover n i : A} (hcover : Covers m J c cover)
    (hn : Matching m C G c cover n)
    (hi : UnitImageSieveOn m C F M p c cover n i) : Covers m J c i := by
  have hisieve := unit_image_sieve_law U L hC1 hJ HF H hread hn hi
  apply hJ.local_character c cover i hcover hisieve
  intro d u hu hus
  obtain ⟨a, hna, _⟩ := hn.total u hus
  have haf : PlusFiber m M p d a := by
    have hh := (matching_read_at L hn hu hna).2
    rw [hread] at hh
    exact hh
  obtain ⟨z, t, f, hz, htz, hpz⟩ := haf
  obtain ⟨htcover, hf⟩ := matching_object_at H.matching hz htz
  obtain ⟨j, _hjU, hj, hjsieve⟩ := pullback_exists U L hC1 hu hisieve
  have htj : Sub m 1 t j := by
    intro v hvt
    obtain ⟨_hvArrow, e, hv⟩ := hf.sieve.typed v hvt
    obtain ⟨x, hfx, _⟩ := hf.total v hvt
    obtain ⟨w, hw, hwhom⟩ := co_exists L hv hu
    obtain ⟨b, hab, _⟩ := plus_act_total U L hC1 hJ HF H hv
      ⟨z, t, f, hz, htz, hpz⟩
    have habG : (G.read m).act v a b := by rw [hread]; exact hab
    have hnb : FirstGraph2 m n w b :=
      hn.compatible d e u v w a b hu hv hw hus hna habG
    have hunit : PlusUnit m C F M p e x b :=
      plus_local_section U L hC1 hJ HF H hv htz hpz hfx hab
    have hwi : m 1 w i := (hi w).mpr
      ⟨hn.sieve.downward d e u v w hu hv hw hus, e, b, x, hwhom, hnb, hunit⟩
    exact (pullback_mem_iff L hu hj v).mpr ⟨e, w, hv, hw, hwi⟩
  exact ⟨j, hj, cover_upward U L hC1 hJ htcover hjsieve htj⟩

/-- The exact graph relation of the unique preimages on the unit-image sieve. -/
def UnitLiftRead (m : Membership A) (C : CatFields A)
    (F : PresheafCode A) (M p c n i u x : A) : Prop :=
  m 1 u i ∧ ∃ d a, Hom m C d c u ∧
    FirstGraph2 m n u a ∧ PlusUnit m C F M p d x a

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem unit_image_matching_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p)
    (sep : IsSeparated m C J F)
    {c cover n i : A} (hn : Matching m C G c cover n)
    (hi : UnitImageSieveOn m C F M p c cover n i) :
    ∃ f, HU m f ∧ Matching m C F c i f ∧
      ∀ u x, FirstGraph2 m f u x ↔ UnitLiftRead m C F M p c n i u x := by
  have hisieve := unit_image_sieve_law U L hC1 hJ HF H hread hn hi
  let R : A → A → Prop := UnitLiftRead m C F M p c n i
  have hdef : FixedDefAt m 2 (fun z => ∃ u x, Pair1 m u x z ∧ R u x) := by
    dsimp [R, UnitLiftRead]
    fo_fixed
  have hcoords : ∀ u x, R u x → HU m u ∧ HU m x := by
    rintro u x ⟨hui, d, a, _hu, _hna, hunit⟩
    exact ⟨hu_member2 hC1 (hisieve.typed u hui).1, presheaf_value_hu HF hunit.1⟩
  obtain ⟨f, hfU, hf, read⟩ := first_binary_code_exists U hdef hcoords
  have hmatch : Matching m C F c i f := by
    constructor
    · exact hisieve
    · intro z hz
      obtain ⟨u, x, hpair, hui, d, a, hu, _hna, hunit⟩ := (hf z).mp hz
      exact ⟨u, x, hpair, hui, d, hu, hunit.1⟩
    · intro u hui
      obtain ⟨_hus, d, a, x, hu, hna, hunit⟩ := (hi u).mp hui
      refine ⟨x, (read u x).mpr ⟨hui, d, a, hu, hna, hunit⟩, ?_⟩
      intro y hy
      obtain ⟨_hui', e, b, hv, hnb, hyunit⟩ := (read u y).mp hy
      have hed : e = d := (hom_ends L hv hu).1
      subst e
      have hba : b = a := matching_read_unique hn hnb hna
      subst b
      exact plus_unit_injective_of_separated U L hC1 hJ HF H sep hyunit hunit
    · intro d e u v w x y hu hv hw hui hfx hxy
      obtain ⟨_hui', d', a, hu', hna, hunit⟩ := (read u x).mp hfx
      have hdd : d' = d := (hom_ends L hu' hu).1
      subst d'
      obtain ⟨b, hab, _⟩ := plus_act_total U L hC1 hJ HF H hv (plus_unit_typed hunit).2
      have habG : (G.read m).act v a b := by rw [hread]; exact hab
      have hus : m 1 u cover := ((hi u).mp hui).1
      have hnb : FirstGraph2 m n w b :=
        hn.compatible d e u v w a b hu hv hw hus hna habG
      have hyunit : PlusUnit m C F M p e y b :=
        plus_unit_natural U L hC1 hJ HF H hv hxy hunit hab
      exact (read w y).mpr ⟨hisieve.downward d e u v w hu hv hw hui,
        e, b, co_hom L hv hu hw, hnb, hyunit⟩
  exact ⟨f, hfU, hmatch, read⟩

/-- The class of the lifted matching family amalgamates the original
plus-valued matching family. Equality is tested after restriction to the
pullback of the represented unit-image cover. -/
theorem plus_amalgamation_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p)
    (sep : IsSeparated m C J F)
    {c cover n : A} (hcover : Covers m J c cover)
    (hn : Matching m C G c cover n) :
    ∃ e, Amalgamates m C G c cover n e := by
  have LP := plus_law U L hC1 hJ HF H
  obtain ⟨i, _hiU, hi, _hisieve⟩ := unit_image_sieve_exists U L hC1 hJ HF H hread hn
  have hicover := unit_image_sieve_covers U L hC1 hJ HF H hread hcover hn hi
  obtain ⟨f, _hfU, hf, read⟩ := unit_image_matching_exists U L hC1 hJ HF H hread sep hn hi
  obtain ⟨z, htz⟩ := exists_triple U.1.2.1 c i f
  have hz : m 2 z M := (H.matching z).mpr ⟨c, i, f, htz, hicover, hf⟩
  obtain ⟨e, he, _⟩ := H.quotient.projection.2 z hz
  have hef : PlusFiber m M p c e := ⟨z, i, f, hz, htz, he.2⟩
  refine ⟨e, ?_, ?_⟩
  · rw [hread]
    exact hef
  · intro u a hus hna
    obtain ⟨_huArrow, d, hu⟩ := hn.sieve.typed u hus
    have haf : PlusFiber m M p d a := by
      have hh := (matching_read_at L hn hu hna).2
      rw [hread] at hh
      exact hh
    obtain ⟨b, heb, _⟩ := plus_act_total U L hC1 hJ HF H hu hef
    have hbf : PlusFiber m M p d b := (act_output L LP hu heb).2
    obtain ⟨t, ht, htcover⟩ := hJ.pullback d c u i hu hicover
    have hba : b = a := by
      apply plus_local_equality U L hC1 hJ HF H htcover hbf haf
      intro k v hv hvt
      obtain ⟨k', w, hv', hw, hwi⟩ := (pullback_mem_iff L hu ht v).mp hvt
      have hkk : k' = k := (hom_ends L hv' hv).1
      subst k'
      have hwhom : Hom m C k c w := co_hom L hv hu hw
      obtain ⟨x, hfx, _⟩ := hf.total w hwi
      obtain ⟨_hwi', k', a', hwhom', hna', hunit⟩ := (read w x).mp hfx
      have hkk : k' = k := (hom_ends L hwhom' hwhom).1
      subst k'
      obtain ⟨b', hbb', _⟩ := plus_act_total U L hC1 hJ HF H hv hbf
      have heb' : PlusAct m C M p w e b' := LP.comp u v w e b b' hw heb hbb'
      have hunit' : PlusUnit m C F M p k x b' :=
        plus_local_section U L hC1 hJ HF H hwhom htz he.2 hfx heb'
      have hba' : b' = a' := plus_unit_unique U H hunit' hunit
      obtain ⟨a'', haa'', _⟩ := plus_act_total U L hC1 hJ HF H hv haf
      have haaG : (G.read m).act v a a'' := by rw [hread]; exact haa''
      have hna'' : FirstGraph2 m n w a'' :=
        hn.compatible d k u v w a a'' hu hv hw hus hna haaG
      have haa' : a'' = a' := matching_read_unique hn hna'' hna'
      have hab' : PlusAct m C M p v a b' := (haa'.trans hba'.symm) ▸ haa''
      exact ⟨b', hbb', hab'⟩
    rw [hread]
    exact hba ▸ heb

/-- The actual plus presheaf of a separated represented presheaf is a
sheaf for every represented covering matching family. -/
theorem plus_isSheaf_of_separated (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r q p)
    (hread : G.read m = PlusData m C M p)
    (sep : IsSeparated m C J F) : IsSheaf m C J G := by
  intro c cover n hcover hn
  obtain ⟨e, he⟩ := plus_amalgamation_exists U L hC1 hJ HF H hread sep hcover hn
  exact ⟨e, he, fun e' he' =>
    plus_isSeparated U L hC1 hJ HF H hread c cover n hcover hn e' e he' he⟩

/-- Two actual bounded plus constructions yield a represented HU sheaf.
The witnesses retain both literal quotient objects and both exact
readout equations for the universal-property construction. -/
theorem hu_double_plus_sheaf (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J : A} {F : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) :
    ∃ M₁ r₁ q₁ p₁, ∃ G : PresheafCode A,
      ∃ M₂ r₂ q₂ p₂, ∃ S : PresheafCode A,
        PlusObjectOn m C J F M₁ r₁ q₁ p₁ ∧ PresheafOn m C G ∧
        G.read m = PlusData m C M₁ p₁ ∧
        PlusObjectOn m C J G M₂ r₂ q₂ p₂ ∧ PresheafOn m C S ∧
        S.read m = PlusData m C M₂ p₂ ∧ IsSheaf m C J S := by
  obtain ⟨M₁, r₁, q₁, p₁, G, H₁, HG, readG⟩ := hu_plus_presheaf U L hC0 hC1 hJ HF
  have sepG : IsSeparated m C J G := plus_isSeparated U L hC1 hJ HF H₁ readG
  obtain ⟨M₂, r₂, q₂, p₂, S, H₂, HS, readS⟩ := hu_plus_presheaf U L hC0 hC1 hJ HG
  exact ⟨M₁, r₁, q₁, p₁, G, M₂, r₂, q₂, p₂, S, H₁, HG, readG,
    H₂, HS, readS, plus_isSheaf_of_separated U L hC1 hJ HG H₂ readS sepG⟩

end MLEST.HUInfinity.Sheafification
