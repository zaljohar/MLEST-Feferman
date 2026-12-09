import MLEST.HUInfinity.SheafSites
import MLEST.HUInfinity.SheafMatching
import MLEST.HUInfinity.SheafPlusQuotient

/-!
# Actual restrictions and canonical matching families

The output matching graphs are constructed by the existing fixed-container
comprehension at grade two. Their matching laws are proved from the original
category and presheaf laws. No resulting matching family is assumed.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- Reading a matching graph recovers its represented domain and fiber. -/
theorem matching_read_typed {C : CatFields A} {F : PresheafCode A}
    {c s q u x : A} (hq : Matching m C F c s q)
    (hx : FirstGraph2 m q u x) :
    m 1 u s ∧ ∃ d, Hom m C d c u ∧ (F.read m).fib d x := by
  obtain ⟨p, hp, hm⟩ := hx
  obtain ⟨u', x', hp', hu, d, hd, hfx⟩ := hq.typed p hm
  obtain ⟨rfl, rfl⟩ := pair_coordinates hp hp'
  exact ⟨hu, d, hd, hfx⟩

theorem matching_read_at {C : CatFields A} (L : CatLaws m C)
    {F : PresheafCode A} {c d s q u x : A}
    (hq : Matching m C F c s q) (hu : Hom m C d c u)
    (hx : FirstGraph2 m q u x) : m 1 u s ∧ (F.read m).fib d x := by
  obtain ⟨hs, e, he, hfx⟩ := matching_read_typed hq hx
  have hed : e = d := (hom_ends L he hu).1
  exact ⟨hs, hed ▸ hfx⟩

theorem matching_read_unique {C : CatFields A} {F : PresheafCode A}
    {c s q u x y : A} (hq : Matching m C F c s q)
    (hx : FirstGraph2 m q u x) (hy : FirstGraph2 m q u y) : x = y := by
  obtain ⟨z, _hz, unique⟩ := hq.total u (matching_read_typed hq hx).1
  exact (unique x hx).trans (unique y hy).symm

/-- Exact first-read graphs determine the actual matching-family label. -/
theorem matching_ext (ext : Ext m 1) {C : CatFields A}
    {F : PresheafCode A} {c s t q r : A}
    (hq : Matching m C F c s q) (hr : Matching m C F c t r)
    (he : ∀ u x, FirstGraph2 m q u x ↔ FirstGraph2 m r u x) : q = r := by
  apply ext q r
  intro p
  constructor
  · intro hp
    obtain ⟨u, x, hpair, _hs, _hrest⟩ := hq.typed p hp
    obtain ⟨p', hpair', hp'⟩ := (he u x).mp ⟨p, hpair, hp⟩
    have eq : p' = p := pair_code_unique ext hpair' hpair
    exact eq ▸ hp'
  · intro hp
    obtain ⟨u, x, hpair, _hs, _hrest⟩ := hr.typed p hp
    obtain ⟨p', hpair', hp'⟩ := (he u x).mpr ⟨p, hpair, hp⟩
    have eq : p' = p := pair_code_unique ext hpair' hpair
    exact eq ▸ hp'

/-- A fixed definable binary relation on HU coordinates has a literal HU
graph with exact first-extension and first-graph readout equations. -/
theorem first_binary_code_exists (U : UnlimitedTheory m) {R : A → A → Prop}
    (hdef : FixedDefAt m 2 (fun p => ∃ u x, Pair1 m u x p ∧ R u x))
    (hR : ∀ u x, R u x → HU m u ∧ HU m x) :
    ∃ q, HU m q ∧
      Rep m 1 q (fun p => ∃ u x, Pair1 m u x p ∧ R u x) ∧
      ∀ u x, FirstGraph2 m q u x ↔ R u x := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨q, hq⟩ := fixed_comprehend (U.2.1 2 le_rfl) hdef
  have hu : HU m q := by
    apply hu_collection L.comp L.uc
    intro p hp
    obtain ⟨u, x, hpair, hr⟩ := (hq p).mp hp
    exact hu_pair L.comp L.uc U.1.1.ext1 (hR u x hr).1 (hR u x hr).2 hpair
  have hrel : RelCode m q R := hq
  exact ⟨q, hu, fun p => (hu_uniform hu p).trans (hq p),
    fun u x => (graph_first_iff hu u x).trans (rel_read U.1.2.1 hrel u x)⟩

/-- The fixed exact graph formula for a restricted matching family.
The represented pullback sieve supplies the domain of the resulting graph. -/
def RestrictedMatchingRead (m : Membership A) (C : CatFields A)
    (u t q v x : A) : Prop :=
  m 1 v t ∧ ∃ w, Co m C u v w ∧ FirstGraph2 m q w x

/-- Restriction of an actual matching family along a category arrow.
The returned graph is HU, is a matching family on the supplied pullback
sieve, and has the exact desired graph values. -/
theorem matching_restrict_exists (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c d u s t q : A} (hu : Hom m C d c u)
    (hq : Matching m C F c s q) (ht : PullbackSieve m C u s t) :
    ∃ r, HU m r ∧ Matching m C F d t r ∧
      ∀ v x, FirstGraph2 m r v x ↔ RestrictedMatchingRead m C u t q v x := by
  have hsieve : SieveOn m C d t := pullback_is_sieve L hu hq.sieve ht
  let R : A → A → Prop := RestrictedMatchingRead m C u t q
  have hdef : FixedDefAt m 2 (fun p => ∃ v x, Pair1 m v x p ∧ R v x) := by
    dsimp [R, RestrictedMatchingRead]
    fo_fixed
  have hcoords : ∀ v x, R v x → HU m v ∧ HU m x := by
    rintro v x ⟨hvt, w, _hw, hx⟩
    obtain ⟨_hws, e, _he, hfx⟩ := matching_read_typed hq hx
    exact ⟨hu_member2 hC1 (hsieve.typed v hvt).1, presheaf_value_hu HF hfx⟩
  obtain ⟨r, hrU, hr, read⟩ := first_binary_code_exists U hdef hcoords
  have H : Matching m C F d t r := by
    constructor
    · exact hsieve
    · intro p hp
      obtain ⟨v, x, hpair, hvt, w, hw, hx⟩ := (hr p).mp hp
      obtain ⟨_ha, e, hv⟩ := hsieve.typed v hvt
      have hwm : Hom m C e c w := co_hom L hv hu hw
      have hfx : (F.read m).fib e x := (matching_read_at L hq hwm hx).2
      exact ⟨v, x, hpair, hvt, e, hv, hfx⟩
    · intro v hvt
      obtain ⟨a, b, c', w, _hv, _hu, hw, hws⟩ := (ht v).mp hvt
      obtain ⟨x, hx, unique⟩ := hq.total w hws
      refine ⟨x, (read v x).mpr ⟨hvt, w, hw, hx⟩, ?_⟩
      intro y hy
      obtain ⟨_hvt', w', hw', hy'⟩ := (read v y).mp hy
      have eq : w' = w := co_unique L hw' hw
      subst w'
      exact unique y hy'
    · intro e f v w z x y hv hw hvw hvt hx hy
      obtain ⟨_hvt', uv, huv, hqx⟩ := (read v x).mp hx
      have huvHom : Hom m C e c uv := co_hom L hv hu huv
      have hzHom : Hom m C f d z := co_hom L hw hv hvw
      obtain ⟨uz, huz, _huzHom⟩ := co_exists L hzHom hu
      obtain ⟨uvw, huvW, _huvwHom⟩ := co_exists L hw huvHom
      have eq : uz = uvw := co_assoc L hvw huv huz huvW
      have huvS : m 1 uv s := (matching_read_typed hq hqx).1
      have hqy : FirstGraph2 m q uvw y :=
        hq.compatible e f uv w uvw x y huvHom hw huvW huvS hqx hy
      exact (read z y).mpr ⟨hsieve.downward e f v w z hv hw hvw hvt,
        uz, huz, eq.symm ▸ hqy⟩
  exact ⟨r, hrU, H, read⟩

/-- The pointwise equation for the canonical matching family of a section. -/
def CanonicalMatchingRead (m : Membership A) (F : PresheafCode A)
    (s x u y : A) : Prop := m 1 u s ∧ (F.read m).act u x y

/-- Restrictions of a section form an actual represented matching family
on any represented sieve. The section amalgamates it by construction. -/
theorem section_matching_exists (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F : PresheafCode A} (HF : PresheafOn m C F) {c s x : A}
    (hsieve : SieveOn m C c s) (hx : (F.read m).fib c x) :
    ∃ q, HU m q ∧ Matching m C F c s q ∧
      Amalgamates m C F c s q x ∧
      ∀ u y, FirstGraph2 m q u y ↔ CanonicalMatchingRead m F s x u y := by
  let R : A → A → Prop := CanonicalMatchingRead m F s x
  have hdef : FixedDefAt m 2 (fun p => ∃ u y, Pair1 m u y p ∧ R u y) := by
    dsimp [R, CanonicalMatchingRead]
    fo_fixed
  have hcoords : ∀ u y, R u y → HU m u ∧ HU m y := by
    rintro u y ⟨hu, hy⟩
    obtain ⟨d, e, _hom, _hfx, hfy⟩ := HF.law.typedAct u x y hy
    exact ⟨hu_member2 hC1 (hsieve.typed u hu).1, presheaf_value_hu HF hfy⟩
  obtain ⟨q, hqU, hq, read⟩ := first_binary_code_exists U hdef hcoords
  have H : Matching m C F c s q := by
    constructor
    · exact hsieve
    · intro p hp
      obtain ⟨u, y, hpair, hu, hy⟩ := (hq p).mp hp
      obtain ⟨_ha, d, hhom⟩ := hsieve.typed u hu
      exact ⟨u, y, hpair, hu, d, hhom, (act_output L HF.law hhom hy).2⟩
    · intro u hu
      obtain ⟨_ha, d, hhom⟩ := hsieve.typed u hu
      obtain ⟨y, hy, unique⟩ := HF.law.total d c u x hhom hx
      refine ⟨y, (read u y).mpr ⟨hu, hy⟩, ?_⟩
      intro z hz
      exact unique z ((read u z).mp hz).2
    · intro d e u v w a b hu hv hw hus ha hb
      exact (read w b).mpr ⟨hsieve.downward d e u v w hu hv hw hus,
        HF.law.comp u v w x a b hw ((read u a).mp ha).2 hb⟩
  have ham : Amalgamates m C F c s q x :=
    ⟨hx, fun u y _hu hy => ((read u y).mp hy).2⟩
  exact ⟨q, hqU, H, ham, read⟩

/-- The maximal-sieve matching family used to construct the plus unit. -/
theorem canonical_matching_exists (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F : PresheafCode A} (HF : PresheafOn m C F) {c s x : A}
    (hs : MaximalSieve m C c s) (hx : (F.read m).fib c x) :
    ∃ q, HU m q ∧ Matching m C F c s q ∧
      Amalgamates m C F c s q x ∧
      ∀ u y, FirstGraph2 m q u y ↔ CanonicalMatchingRead m F s x u y :=
  section_matching_exists U L hC1 HF (maximal_is_sieve L hs) hx

/-- If u is in the original matching family, its restricted graph is
exactly the canonical family of restrictions of the value at u. -/
theorem restricted_read_of_member {C : CatFields A} (L : CatLaws m C)
    {F : PresheafCode A} (HF : PresheafOn m C F)
    {c d u s t q x : A} (hu : Hom m C d c u)
    (hq : Matching m C F c s q) (ht : PullbackSieve m C u s t)
    (hx : FirstGraph2 m q u x) (v y : A) :
    RestrictedMatchingRead m C u t q v y ↔
      CanonicalMatchingRead m F t x v y := by
  have hsieve := pullback_is_sieve L hu hq.sieve ht
  have huS : m 1 u s := (matching_read_typed hq hx).1
  have hfx : (F.read m).fib d x := (matching_read_at L hq hu hx).2
  constructor
  · rintro ⟨hvt, w, hw, hwy⟩
    obtain ⟨_ha, e, hv⟩ := hsieve.typed v hvt
    obtain ⟨z, hz, _unique⟩ := HF.law.total e d v x hv hfx
    have hwz : FirstGraph2 m q w z :=
      hq.compatible d e u v w x z hu hv hw huS hx hz
    have eq : z = y := matching_read_unique hq hwz hwy
    exact ⟨hvt, eq ▸ hz⟩
  · rintro ⟨hvt, hy⟩
    obtain ⟨_ha, e, hv⟩ := hsieve.typed v hvt
    obtain ⟨w, hw, _hwhom⟩ := co_exists L hv hu
    exact ⟨hvt, w, hw, hq.compatible d e u v w x y hu hv hw huS hx hy⟩

/-- The sectionwise local-equality formulation of separatedness follows
from the concrete matching-family definition. -/
theorem separated_local_equality (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J : A} (hJ : TopologyOn m C J) {F : PresheafCode A}
    (HF : PresheafOn m C F) (sep : IsSeparated m C J F)
    {c s x y : A} (hcover : Covers m J c s)
    (hx : (F.read m).fib c x) (hy : (F.read m).fib c y)
    (he : ∀ u z, m 1 u s → ((F.read m).act u x z ↔ (F.read m).act u y z)) :
    x = y := by
  obtain ⟨q, _hqU, hq, hamx, read⟩ :=
    section_matching_exists U L hC1 HF (cover_typed hJ hcover).2 hx
  have hamy : Amalgamates m C F c s q y := by
    refine ⟨hy, ?_⟩
    intro u z hus hqz
    exact (he u z hus).mp ((read u z).mp hqz).2
  exact sep c s q hcover hq x y hamx hamy

/-- A local equality witness pulls back to a local equality witness for
the constructed restriction graphs. This is the well-definedness step
for restriction of the literal plus quotient classes. -/
theorem local_refinement_pullback {C : CatFields A} (L : CatLaws m C)
    {J : A} (hJ : TopologyOn m C J)
    {c d u s f t g s' f' t' g' : A} (hu : Hom m C d c u)
    (hlocal : LocalRefinement m J c s f t g)
    (hs : PullbackSieve m C u s s') (ht : PullbackSieve m C u t t')
    (hf : ∀ v x, FirstGraph2 m f' v x ↔ RestrictedMatchingRead m C u s' f v x)
    (hg : ∀ v x, FirstGraph2 m g' v x ↔ RestrictedMatchingRead m C u t' g v x) :
    LocalRefinement m J d s' f' t' g' := by
  obtain ⟨i, hi, his, hit, agree⟩ := hlocal
  obtain ⟨j, hj, hjcover⟩ := hJ.pullback d c u i hu hi
  have hjs : Sub m 1 j s' := pullback_mono his hj hs
  have hjt : Sub m 1 j t' := pullback_mono hit hj ht
  refine ⟨j, hjcover, hjs, hjt, ?_⟩
  intro v x hvj
  obtain ⟨a, b, e, w, _hv, _hu, hw, hwi⟩ := (hj v).mp hvj
  constructor
  · intro hvf
    obtain ⟨_hvs, w', hw', hfx⟩ := (hf v x).mp hvf
    have he : w' = w := co_unique L hw' hw
    subst w'
    exact (hg v x).mpr ⟨hjt v hvj, w, hw, (agree w x hwi).mp hfx⟩
  · intro hvg
    obtain ⟨_hvt, w', hw', hgx⟩ := (hg v x).mp hvg
    have he : w' = w := co_unique L hw' hw
    subst w'
    exact (hf v x).mpr ⟨hjs v hvj, w, hw, (agree w x hwi).mpr hgx⟩

/-- Identity restriction preserves every actual matching graph value. -/
theorem restricted_identity_read {C : CatFields A} (L : CatLaws m C)
    {F : PresheafCode A} {c i s q : A} (hi : Id m C c i)
    (hq : Matching m C F c s q) (v x : A) :
    FirstGraph2 m q v x ↔ RestrictedMatchingRead m C i s q v x := by
  constructor
  · intro hx
    obtain ⟨hvs, d, hv, _hfx⟩ := matching_read_typed hq hx
    exact ⟨hvs, v, co_leftId L hv hi, hx⟩
  · rintro ⟨hvs, w, hw, hx⟩
    obtain ⟨_ha, d, hv⟩ := hq.sieve.typed v hvs
    have he : w = v := co_unique L hw (co_leftId L hv hi)
    exact he ▸ hx

/-- The successive actual pullback labels also describe pullback along
the composite. This is an equality of represented membership predicates. -/
theorem pullback_composition {C : CatFields A} (L : CatLaws m C)
    {a b c f g h s t v : A} (hg : Hom m C b c g) (hf : Hom m C a b f)
    (hgf : Co m C g f h) (ht : PullbackSieve m C g s t)
    (hv : PullbackSieve m C f t v) : PullbackSieve m C h s v :=
  pullback_composite L hg hf hgf ht hv

/-- Successive restriction graphs have exactly the graph values of
restriction along the composite, with no assumed action-composition law. -/
theorem restricted_composition_read {C : CatFields A} (L : CatLaws m C)
    {F : PresheafCode A} {a b c f g h s t v q r n : A}
    (hg : Hom m C b c g) (hf : Hom m C a b f) (hgf : Co m C g f h)
    (hq : Matching m C F c s q) (ht : PullbackSieve m C g s t)
    (hv : PullbackSieve m C f t v)
    (hr : ∀ k x, FirstGraph2 m r k x ↔ RestrictedMatchingRead m C g t q k x)
    (hn : ∀ k x, FirstGraph2 m n k x ↔ RestrictedMatchingRead m C f v r k x)
    (k x : A) : FirstGraph2 m n k x ↔ RestrictedMatchingRead m C h v q k x := by
  have hh : Hom m C a c h := co_hom L hf hg hgf
  have htsieve := pullback_is_sieve L hg hq.sieve ht
  have hvsieve := pullback_is_sieve L hf htsieve hv
  constructor
  · intro hnx
    obtain ⟨hkv, fk, hfk, hrx⟩ := (hn k x).mp hnx
    obtain ⟨_hfkT, gfk, hgfk, hqx⟩ := (hr fk x).mp hrx
    obtain ⟨_ha, d, hk⟩ := hvsieve.typed k hkv
    obtain ⟨hk', hhk, _hhkHom⟩ := co_exists L hk hh
    have he : gfk = hk' := co_assoc L hfk hgf hgfk hhk
    exact ⟨hkv, hk', hhk, he ▸ hqx⟩
  · rintro ⟨hkv, hk', hhk, hqx⟩
    obtain ⟨_ha, d, hk⟩ := hvsieve.typed k hkv
    obtain ⟨fk, hfk, hfkHom⟩ := co_exists L hk hf
    obtain ⟨gfk, hgfk, _hgfkHom⟩ := co_exists L hfkHom hg
    have he : gfk = hk' := co_assoc L hfk hgf hgfk hhk
    have hqgfk : FirstGraph2 m q gfk x := he.symm ▸ hqx
    have hfkT : m 1 fk t := (ht fk).mpr ⟨d, b, c, gfk,
      hfkHom, hg, hgfk, (matching_read_typed hq hqgfk).1⟩
    exact (hn k x).mpr ⟨hkv, fk, hfk,
      (hr fk x).mpr ⟨hfkT, gfk, hgfk, hqgfk⟩⟩

end MLEST.HUInfinity.Sheafification
