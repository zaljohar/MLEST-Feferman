import MLEST.HUInfinity.SheafPlusMaps

/-!
# Elementwise finite-limit comparisons for represented plus

Terminal, product, and equalizer comparisons are established on the
actual fibers of the represented plus construction. The matching graphs
used in the proofs are constructed by fixed-container comprehension.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

/-- Plus of a pointwise terminal represented presheaf is pointwise terminal. -/
theorem plus_terminal_fiber (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J M r obj p : A} {F : PresheafCode A}
    (hJ : TopologyOn m C J) (HF : PresheafOn m C F)
    (H : PlusObjectOn m C J F M r obj p)
    (hterminal : ∀ c, Ob m C c → ∃! x, (F.read m).fib c x)
    {c : A} (hc : Ob m C c) : ∃! e, PlusFiber m M p c e := by
  obtain ⟨x, hx, _⟩ := hterminal c hc
  obtain ⟨e, he⟩ := plus_unit_exists U L hC1 hJ HF H hx
  refine ⟨e, (plus_unit_typed he).2, ?_⟩
  intro e' he'
  obtain ⟨z, s, f, hz, htz, hpz⟩ := he'
  obtain ⟨w, t, g, hw, htw, hpw⟩ := (plus_unit_typed he).2
  obtain ⟨hs, Hf⟩ := matching_object_at H.matching hz htz
  obtain ⟨ht, Hg⟩ := matching_object_at H.matching hw htw
  obtain ⟨i, _hiU, hi, hinter⟩ := cover_common_refinement U L hC1 hJ hs ht
  apply (plus_projection_eq_iff_local U H hpz hpw htz htw).mpr
  refine ⟨i, hi, fun u hu => ((hinter u).mp hu).1,
    fun u hu => ((hinter u).mp hu).2, ?_⟩
  intro u y hui
  obtain ⟨hus, hut⟩ := (hinter u).mp hui
  obtain ⟨_huArrow, d, hu⟩ := Hf.sieve.typed u hus
  obtain ⟨x₀, _hx₀, unique⟩ := hterminal d (hom_objs L hu).1
  constructor
  · intro hfy
    obtain ⟨a, hga, _⟩ := Hg.total u hut
    have eq : a = y := (unique a (matching_read_at L Hg hu hga).2).trans
      (unique y (matching_read_at L Hf hu hfy).2).symm
    exact eq ▸ hga
  · intro hgy
    obtain ⟨a, hfa, _⟩ := Hf.total u hus
    have eq : a = y := (unique a (matching_read_at L Hf hu hfa).2).trans
      (unique y (matching_read_at L Hg hu hgy).2).symm
    exact eq ▸ hfa

/-- Restrict a matching graph to a represented subsieve. -/
theorem matching_subsieve_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c s f i : A} (Hf : Matching m C F c s f)
    (Hi : SieveOn m C c i) (his : Sub m 1 i s) :
    ∃ g, HU m g ∧ Matching m C F c i g ∧
      ∀ u x, FirstGraph2 m g u x ↔ m 1 u i ∧ FirstGraph2 m f u x := by
  let R : A → A → Prop := fun u x => m 1 u i ∧ FirstGraph2 m f u x
  have hdef : FixedDefAt m 2 (fun z => ∃ u x, Pair1 m u x z ∧ R u x) := by
    dsimp [R]
    fo_fixed
  have hcoords : ∀ u x, R u x → HU m u ∧ HU m x := by
    intro u x h
    obtain ⟨_hus, d, _hu, hx⟩ := matching_read_typed Hf h.2
    exact ⟨hu_member2 hC1 (Hi.typed u h.1).1, presheaf_value_hu HF hx⟩
  obtain ⟨g, hgU, hg, read⟩ := first_binary_code_exists U hdef hcoords
  refine ⟨g, hgU, ?_, read⟩
  constructor
  · exact Hi
  · intro z hz
    obtain ⟨u, x, hp, hui, hfx⟩ := (hg z).mp hz
    obtain ⟨_hus, d, hu, hx⟩ := matching_read_typed Hf hfx
    exact ⟨u, x, hp, hui, d, hu, hx⟩
  · intro u hui
    obtain ⟨x, hx, unique⟩ := Hf.total u (his u hui)
    exact ⟨x, (read u x).mpr ⟨hui, hx⟩, fun y hy => unique y ((read u y).mp hy).2⟩
  · intro d e u v w x y hu hv hw hui hx hxy
    exact (read w y).mpr ⟨Hi.downward d e u v w hu hv hw hui,
      Hf.compatible d e u v w x y hu hv hw (his u hui) ((read u x).mp hx).2 hxy⟩

def PairedMatchingRead (m : Membership A) (i f g u z : A) : Prop :=
  m 1 u i ∧ ∃ x y, Pair1 m x y z ∧ FirstGraph2 m f u x ∧ FirstGraph2 m g u y

/-- Pair two represented matching families on a common subsieve. -/
theorem matching_pair_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F G P : PresheafCode A} (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (hP : P.read m = ProdP m (F.read m) (G.read m))
    {c s f t g i : A} (Hf : Matching m C F c s f) (Hg : Matching m C G c t g)
    (Hi : SieveOn m C c i) (his : Sub m 1 i s) (hit : Sub m 1 i t) :
    ∃ h, HU m h ∧ Matching m C P c i h ∧
      ∀ u z, FirstGraph2 m h u z ↔ PairedMatchingRead m i f g u z := by
  have L2 := U.1.1.levels 2 le_rfl
  let R := PairedMatchingRead m i f g
  have hdef : FixedDefAt m 2 (fun p => ∃ u z, Pair1 m u z p ∧ R u z) := by
    dsimp [R, PairedMatchingRead]
    fo_fixed
  have hcoords : ∀ u z, R u z → HU m u ∧ HU m z := by
    rintro u z ⟨hui, x, y, hp, hfx, hgy⟩
    obtain ⟨_hus, d, _hu, hx⟩ := matching_read_typed Hf hfx
    obtain ⟨_hut, e, _hv, hy⟩ := matching_read_typed Hg hgy
    exact ⟨hu_member2 hC1 (Hi.typed u hui).1,
      hu_pair L2.comp L2.uc U.1.1.ext1 (presheaf_value_hu HF hx) (presheaf_value_hu HG hy) hp⟩
  obtain ⟨h, hhU, hh, read⟩ := first_binary_code_exists U hdef hcoords
  refine ⟨h, hhU, ?_, read⟩
  constructor
  · exact Hi
  · intro p hp
    obtain ⟨u, z, hup, hui, x, y, hxy, hfx, hgy⟩ := (hh p).mp hp
    obtain ⟨_huArrow, d, hu⟩ := Hi.typed u hui
    refine ⟨u, z, hup, hui, d, hu, ?_⟩
    rw [hP]
    exact ⟨x, y, hxy, (matching_read_at L Hf hu hfx).2, (matching_read_at L Hg hu hgy).2⟩
  · intro u hui
    obtain ⟨x, hx, _⟩ := Hf.total u (his u hui)
    obtain ⟨y, hy, _⟩ := Hg.total u (hit u hui)
    obtain ⟨z, hz⟩ := exists_pair U.1.2.1 x y
    refine ⟨z, (read u z).mpr ⟨hui, x, y, hz, hx, hy⟩, ?_⟩
    intro z' hz'
    obtain ⟨_hui, x', y', hxy', hx', hy'⟩ := (read u z').mp hz'
    have ex : x' = x := matching_read_unique Hf hx' hx
    have ey : y' = y := matching_read_unique Hg hy' hy
    subst x'
    subst y'
    exact pair_code_unique U.1.1.ext1 hxy' hz
  · intro d e u v w z z' hu hv hw hui hz hzz'
    obtain ⟨_hui, x, y, hxy, hx, hy⟩ := (read u z).mp hz
    rw [hP] at hzz'
    obtain ⟨a, b, a', b', hab, hab', hax, hby⟩ := hzz'
    obtain ⟨exa, eyb⟩ := pair_coordinates hxy hab
    subst a
    subst b
    exact (read w z').mpr ⟨Hi.downward d e u v w hu hv hw hui,
      a', b', hab', Hf.compatible d e u v w x a' hu hv hw (his u hui) hx hax,
      Hg.compatible d e u v w y b' hu hv hw (hit u hui) hy hby⟩

theorem paired_matching_fst_read (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) {F G : PresheafCode A}
    {n c s f t g i h : A} (Hf : Matching m C F c s f) (Hg : Matching m C G c t g)
    (hit : Sub m 1 i t)
    (hn : ∀ c z x, Ter m 2 n c z x ↔ FstN m (F.read m) (G.read m) c z x)
    (read : ∀ u z, FirstGraph2 m h u z ↔ PairedMatchingRead m i f g u z)
    (u x : A) : MappedMatchingRead m C n c h u x ↔ m 1 u i ∧ FirstGraph2 m f u x := by
  constructor
  · rintro ⟨d, z, _hu, hhz, hnx⟩
    obtain ⟨hui, a, b, hab, hfa, _hgb⟩ := (read u z).mp hhz
    obtain ⟨y, hxy, _hFx, _hGy⟩ := (hn d z x).mp hnx
    have hax : a = x := (pair_coordinates hab hxy).1
    exact ⟨hui, hax ▸ hfa⟩
  · rintro ⟨hui, hfx⟩
    obtain ⟨_hus, d, hu, hFx⟩ := matching_read_typed Hf hfx
    obtain ⟨y, hgy, _⟩ := Hg.total u (hit u hui)
    obtain ⟨z, hxy⟩ := exists_pair U.1.2.1 x y
    exact ⟨d, z, hu, (read u z).mpr ⟨hui, x, y, hxy, hfx, hgy⟩,
      (hn d z x).mpr ⟨y, hxy, hFx, (matching_read_at L Hg hu hgy).2⟩⟩

theorem paired_matching_snd_read (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) {F G : PresheafCode A}
    {n c s f t g i h : A} (Hf : Matching m C F c s f) (Hg : Matching m C G c t g)
    (his : Sub m 1 i s)
    (hn : ∀ c z y, Ter m 2 n c z y ↔ SndN m (F.read m) (G.read m) c z y)
    (read : ∀ u z, FirstGraph2 m h u z ↔ PairedMatchingRead m i f g u z)
    (u y : A) : MappedMatchingRead m C n c h u y ↔ m 1 u i ∧ FirstGraph2 m g u y := by
  constructor
  · rintro ⟨d, z, _hu, hhz, hny⟩
    obtain ⟨hui, a, b, hab, _hfa, hgb⟩ := (read u z).mp hhz
    obtain ⟨x, hxy, _hFx, _hGy⟩ := (hn d z y).mp hny
    have hby : b = y := (pair_coordinates hab hxy).2
    exact ⟨hui, hby ▸ hgb⟩
  · rintro ⟨hui, hgy⟩
    obtain ⟨_hut, d, hu, hGy⟩ := matching_read_typed Hg hgy
    obtain ⟨x, hfx, _⟩ := Hf.total u (his u hui)
    obtain ⟨z, hxy⟩ := exists_pair U.1.2.1 x y
    exact ⟨d, z, hu, (read u z).mpr ⟨hui, x, y, hxy, hfx, hgy⟩,
      (hn d z y).mpr ⟨x, hxy, (matching_read_at L Hf hu hfx).2, hGy⟩⟩

/-- The actual product comparison is a bijection on each fiber. -/
theorem plus_product_fiber (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J MP rP objP pP MF rF objF pF MG rG objG pG n k : A}
    {F G P : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G) (HP : PresheafOn m C P)
    (hP : P.read m = ProdP m (F.read m) (G.read m))
    (Hn : NaturalCode m C P F n) (Hk : NaturalCode m C P G k)
    (hn : ∀ c z x, Ter m 2 n c z x ↔ FstN m (F.read m) (G.read m) c z x)
    (hk : ∀ c z y, Ter m 2 k c z y ↔ SndN m (F.read m) (G.read m) c z y)
    (PP : PlusObjectOn m C J P MP rP objP pP)
    (PF : PlusObjectOn m C J F MF rF objF pF)
    (PG : PlusObjectOn m C J G MG rG objG pG)
    {c a b : A} (ha : PlusFiber m MF pF c a) (hb : PlusFiber m MG pG c b) :
    ∃! e, PlusFiber m MP pP c e ∧
      PlusMap m C n MP pP MF pF c e a ∧ PlusMap m C k MP pP MG pG c e b := by
  obtain ⟨zF, s, f, hzF, htzF, hpzF⟩ := ha
  obtain ⟨zG, t, g, hzG, htzG, hpzG⟩ := hb
  obtain ⟨hs, Hf⟩ := matching_object_at PF.matching hzF htzF
  obtain ⟨ht, Hg⟩ := matching_object_at PG.matching hzG htzG
  obtain ⟨i, _hiU, hi, hinter⟩ := cover_common_refinement U L hC1 hJ hs ht
  have Hi := (cover_typed hJ hi).2
  have his : Sub m 1 i s := fun u hu => ((hinter u).mp hu).1
  have hit : Sub m 1 i t := fun u hu => ((hinter u).mp hu).2
  obtain ⟨h, _hhU, Hh, readh⟩ := matching_pair_exists U L hC1 HF HG hP Hf Hg Hi his hit
  obtain ⟨f', _hfU, Hf', readf⟩ := matching_subsieve_exists U L hC1 HF Hf Hi his
  obtain ⟨g', _hgU, Hg', readg⟩ := matching_subsieve_exists U L hC1 HG Hg Hi hit
  obtain ⟨z, htz⟩ := exists_triple U.1.2.1 c i h
  obtain ⟨zF', htzF'⟩ := exists_triple U.1.2.1 c i f'
  obtain ⟨zG', htzG'⟩ := exists_triple U.1.2.1 c i g'
  have hz : m 2 z MP := (PP.matching z).mpr ⟨c, i, h, htz, hi, Hh⟩
  have hzF' : m 2 zF' MF := (PF.matching zF').mpr ⟨c, i, f', htzF', hi, Hf'⟩
  have hzG' : m 2 zG' MG := (PG.matching zG').mpr ⟨c, i, g', htzG', hi, Hg'⟩
  obtain ⟨e, he, _⟩ := PP.quotient.projection.2 z hz
  obtain ⟨a', ha', _⟩ := PF.quotient.projection.2 zF' hzF'
  obtain ⟨b', hb', _⟩ := PG.quotient.projection.2 zG' hzG'
  have haa : a' = a := by
    apply (plus_projection_eq_iff_local U PF ha'.2 hpzF htzF' htzF).mpr
    exact ⟨i, hi, (fun _ h => h), his,
      fun u x hui => (readf u x).trans (and_iff_right hui)⟩
  have hbb : b' = b := by
    apply (plus_projection_eq_iff_local U PG hb'.2 hpzG htzG' htzG).mpr
    exact ⟨i, hi, (fun _ h => h), hit,
      fun u y hui => (readg u y).trans (and_iff_right hui)⟩
  subst a'
  subst b'
  have hen : PlusMap m C n MP pP MF pF c e a :=
    ⟨z, i, h, zF', f', hz, htz, he.2, hzF', htzF', ha'.2,
      fun u x => (readf u x).trans (paired_matching_fst_read U L Hf Hg hit hn readh u x).symm⟩
  have hek : PlusMap m C k MP pP MG pG c e b :=
    ⟨z, i, h, zG', g', hz, htz, he.2, hzG', htzG', hb'.2,
      fun u y => (readg u y).trans (paired_matching_snd_read U L Hf Hg his hk readh u y).symm⟩
  refine ⟨e, ⟨⟨z, i, h, hz, htz, he.2⟩, hen, hek⟩, ?_⟩
  rintro e' ⟨_he', hen', hek'⟩
  apply plus_map_jointly_injective U L hC1 hJ HP HG Hn Hk PP PF PG ?_ hen' hen hek' hek
  intro d x y a b hna hna' hkb hkb'
  obtain ⟨b₁, hab₁, _haF, _hbG⟩ := (hn d x a).mp hna
  obtain ⟨b₂, hab₂, _haF', _hbG'⟩ := (hn d y a).mp hna'
  obtain ⟨a₁, ha₁b, _haF'', _hbG''⟩ := (hk d x b).mp hkb
  obtain ⟨a₂, ha₂b, _haF''', _hbG'''⟩ := (hk d y b).mp hkb'
  have eb₁ : b₁ = b := (pair_coordinates hab₁ ha₁b).2
  have eb₂ : b₂ = b := (pair_coordinates hab₂ ha₂b).2
  subst b₁
  subst b₂
  exact pair_code_unique U.1.1.ext1 hab₁ hab₂

/-- A matching family whose values satisfy the equalizer predicate is
already a matching family in the represented equalizer presheaf. -/
theorem matching_equalizer_of_values {C : CatFields A} (L : CatLaws m C)
    {F E : PresheafCode A} {a b c s f : A}
    (hE : E.read m = SubP m C (F.read m) (AgreeAt (Ter m 2 a) (Ter m 2 b)))
    (Hf : Matching m C F c s f)
    (hvalues : ∀ d u x, Hom m C d c u → FirstGraph2 m f u x →
      AgreeAt (Ter m 2 a) (Ter m 2 b) d x) : Matching m C E c s f := by
  constructor
  · exact Hf.sieve
  · intro p hp
    obtain ⟨u, x, hpair, hus, d, hu, hx⟩ := Hf.typed p hp
    refine ⟨u, x, hpair, hus, d, hu, ?_⟩
    rw [hE]
    exact ⟨hx, hvalues d u x hu ⟨p, hpair, hp⟩⟩
  · exact Hf.total
  · intro d e u v w x y hu hv hw hus hx hxy
    rw [hE] at hxy
    exact Hf.compatible d e u v w x y hu hv hw hus hx hxy.1

/-- The graph image under a literal inclusion has unchanged values. -/
theorem mapped_inclusion_read {C : CatFields A} {E : PresheafCode A}
    {inc c s f : A} (Hf : Matching m C E c s f)
    (hinc : ∀ c x y, Ter m 2 inc c x y ↔ IdN (E.read m) c x y)
    (u y : A) : MappedMatchingRead m C inc c f u y ↔ FirstGraph2 m f u y := by
  constructor
  · rintro ⟨d, x, _hu, hx, hxy⟩
    have heq : y = x := ((hinc d x y).mp hxy).2
    exact heq.symm ▸ hx
  · intro hy
    obtain ⟨_hus, d, hu, hyfib⟩ := matching_read_typed Hf hy
    exact ⟨d, y, hu, hy, (hinc d y y).mpr ⟨hyfib, rfl⟩⟩

/-- The plus of the actual equalizer has exactly one preimage for every
element equalized by the two plus maps. This is the equalizer comparison
bijection, with literal represented fiber values. -/
theorem plus_equalizer_fiber (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J ME rE objE pE MF rF objF pF MG rG objG pG a b inc : A}
    {F G E : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (hE : E.read m = SubP m C (F.read m) (AgreeAt (Ter m 2 a) (Ter m 2 b)))
    (Ha : NaturalCode m C F G a) (Hb : NaturalCode m C F G b)
    (Hinc : NaturalCode m C E F inc)
    (hinc : ∀ c x y, Ter m 2 inc c x y ↔ IdN (E.read m) c x y)
    (PE : PlusObjectOn m C J E ME rE objE pE)
    (PF : PlusObjectOn m C J F MF rF objF pF)
    (PG : PlusObjectOn m C J G MG rG objG pG)
    {c x : A} (hx : PlusFiber m MF pF c x)
    (heq : ∃ y, PlusMap m C a MF pF MG pG c x y ∧ PlusMap m C b MF pF MG pG c x y) :
    ∃! e, PlusFiber m ME pE c e ∧ PlusMap m C inc ME pE MF pF c e x := by
  obtain ⟨z, s, f, hz, htz, hpz⟩ := hx
  obtain ⟨hs, Hf⟩ := matching_object_at PF.matching hz htz
  obtain ⟨y, hay, hby⟩ := heq
  obtain ⟨g, w, hw, htw, hpw, readg⟩ :=
    plus_map_representation U L hC1 HF HG Ha PF PG htz hpz hay
  obtain ⟨g', w', hw', htw', hpw', readg'⟩ :=
    plus_map_representation U L hC1 HF HG Hb PF PG htz hpz hby
  obtain ⟨i, hi, his, _his', agree⟩ :=
    (plus_projection_eq_iff_local U PG hpw hpw' htw htw').mp rfl
  obtain ⟨f', _hf'U, Hf', readf'⟩ :=
    matching_subsieve_exists U L hC1 HF Hf (cover_typed hJ hi).2 his
  have hvalues : ∀ d u v, Hom m C d c u → FirstGraph2 m f' u v →
      AgreeAt (Ter m 2 a) (Ter m 2 b) d v := by
    intro d u v hu hfv
    obtain ⟨hui, hfv⟩ := (readf' u v).mp hfv
    obtain ⟨z, haz, _⟩ := Ha.law.total d v (matching_read_at L Hf hu hfv).2
    have hgz := (readg u z).mpr ⟨d, v, hu, hfv, haz⟩
    obtain ⟨d', v', hu', hfv', hbz⟩ := (readg' u z).mp ((agree u z hui).mp hgz)
    have hdd : d' = d := (hom_ends L hu' hu).1
    subst d'
    have hvv : v' = v := matching_read_unique Hf hfv' hfv
    subst v'
    exact ⟨z, haz, hbz⟩
  have HEf' := matching_equalizer_of_values L hE Hf' hvalues
  obtain ⟨z', htz'⟩ := exists_triple U.1.2.1 c i f'
  have hzE : m 2 z' ME := (PE.matching z').mpr ⟨c, i, f', htz', hi, HEf'⟩
  have hzF : m 2 z' MF := (PF.matching z').mpr ⟨c, i, f', htz', hi, Hf'⟩
  obtain ⟨e, he, _⟩ := PE.quotient.projection.2 z' hzE
  obtain ⟨x', hx', _⟩ := PF.quotient.projection.2 z' hzF
  have hxx : x' = x := by
    apply (plus_projection_eq_iff_local U PF hx'.2 hpz htz' htz).mpr
    exact ⟨i, hi, (fun _ h => h), his,
      fun u v hui => (readf' u v).trans (and_iff_right hui)⟩
  subst x'
  have hmap : PlusMap m C inc ME pE MF pF c e x :=
    ⟨z', i, f', z', f', hzE, htz', he.2, hzF, htz', hx'.2,
      fun u v => (mapped_inclusion_read HEf' hinc u v).symm⟩
  refine ⟨e, ⟨⟨z', i, f', hzE, htz', he.2⟩, hmap⟩, ?_⟩
  rintro e' ⟨_he', hmap'⟩
  apply plus_map_injective U L Hinc PE PF ?_ hmap' hmap
  intro d v w z hvz hwz
  exact (((hinc d v z).mp hvz).2).symm.trans ((hinc d w z).mp hwz).2

end MLEST.HUInfinity.Sheafification
