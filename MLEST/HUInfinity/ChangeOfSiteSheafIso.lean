import MLEST.HUInfinity.ChangeOfSiteMatchingReverse

/-!
# Stage 15C: sheaf condition is invariant under represented natural isomorphism

The proof transports every *represented* matching family along an actual
HU-coded natural transformation. No arbitrary set of sections is assumed.
Both maps of a categorical isomorphism are HU-coded and their graph
composites are actual first- and second-membership identities.

UNCOMPILED LEAN SOURCE CANDIDATE.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- The represented inverse maps compose to the identity graph on K. -/
theorem hu_iso_left_roundtrip (S : HUSite m)
    {K L : HUPresheaf S} (i : K ≅ L)
    {c x y x' : A} (hf : Ter m 2 i.hom.val c x y)
    (hg : Ter m 2 i.inv.val c y x') : x' = x := by
  have h : Ter m 2 (i.hom ≫ i.inv).val c x x' :=
    (hu_comp_read i.hom i.inv c x x').mpr ⟨y, hf, hg⟩
  rw [i.hom_inv_id] at h
  exact ((hu_id_read K c x x').mp h).2

/-- The reverse represented inverse composite is also an identity. -/
theorem hu_iso_right_roundtrip (S : HUSite m)
    {K L : HUPresheaf S} (i : K ≅ L)
    {c y x y' : A} (hf : Ter m 2 i.inv.val c y x)
    (hg : Ter m 2 i.hom.val c x y') : y' = y := by
  have h : Ter m 2 (i.inv ≫ i.hom).val c y y' :=
    (hu_comp_read i.inv i.hom c y y').mpr ⟨x, hf, hg⟩
  rw [i.inv_hom_id] at h
  exact ((hu_id_read L c y y').mp h).2

/-- Every represented matching graph q for L yields one for K via the
    actual HU-coded inverse graph i.inv. This is built using the original
    fixed comprehension mechanism. -/
theorem iso_matching_pullback_exists (S : HUSite m)
    {K L : HUPresheaf S} (i : K ≅ L)
    {c s q : A} (hq : Matching m S.cat L.code c s q) :
    ∃ qK, Matching m S.cat K.code c s qK ∧
      (∀ u x, FirstGraph2 m qK u x ↔
        MappedMatchingRead m S.cat i.inv.val c q u x) := by
  obtain ⟨qK, _hu, hMatching, read⟩ :=
    matching_map_exists S.theory S.laws S.arrows_hu
      L.valid K.valid i.inv.property hq
  exact ⟨qK, hMatching, read⟩

/-- Isomorphic represented presheaves satisfy exactly the same
    represented sheaf condition.  In particular, the proof of sheaf
    closure does not appeal to a metatheoretic sheaf condition. -/
theorem represented_sheaf_of_iso (S : HUSite m)
    {K L : HUPresheaf S} (i : K ≅ L)
    (hK : IsSheaf m S.cat S.topology K.code) :
    IsSheaf m S.cat S.topology L.code := by
  intro c s q hcover hq
  obtain ⟨qK, hqK, hread⟩ := iso_matching_pullback_exists S i hq
  obtain ⟨k, hk, _⟩ := hK c s qK hcover hqK
  obtain ⟨y, hhom, _⟩ := i.hom.property.law.total c k hk.1
  have hLy : (L.code.read m).fib c y :=
    (i.hom.property.law.typed c k y hhom).2
  have hy : Amalgamates m S.cat L.code c s q y := by
    refine ⟨hLy, ?_⟩
    intro u yu hus hqyu
    obtain ⟨_, d, hu⟩ := hq.sieve.typed u hus
    have hLyu : (L.code.read m).fib d yu :=
      (matching_read_at S.laws hq hu hqyu).2
    obtain ⟨ku, hinv, _⟩ :=
      i.inv.property.law.total d yu hLyu
    have hqKu : FirstGraph2 m qK u ku :=
      (hread u ku).mpr ⟨d, yu, hu, hqyu, hinv⟩
    have hKact : (K.code.read m).act u k ku :=
      hk.2 u ku hus hqKu
    obtain ⟨yu', hLact, _⟩ :=
      L.valid.law.total d c u y hu hLy
    have hhomu : Ter m 2 i.hom.val d ku yu' :=
      i.hom.property.law.natural d c u k ku y yu'
        hu hKact hhom hLact
    have he : yu' = yu := hu_iso_right_roundtrip S i hinv hhomu
    subst yu'
    exact hLact
  refine ⟨y, hy, ?_⟩
  intro y' hy'
  obtain ⟨k', hinv', _⟩ := i.inv.property.law.total c y' hy'.1
  have hMapped : MappedAmalgamates m S.cat K.code i.inv.val c q k' :=
    natural_map_glues_matching_image S i.inv hq hy' hinv'
  have hk' : Amalgamates m S.cat K.code c s qK k' :=
    (mapped_amalgamates_iff hq hread).mpr hMapped
  have hkk : k' = k :=
    (sheaf_isSeparated hK) c s qK hcover hqK k' k hk' hk
  subst k'
  have he : y = y' := hu_iso_right_roundtrip S i hinv' hhom
  exact he.symm

/-- The represented sheaf condition is invariant in both directions. -/
theorem represented_sheaf_iso_iff (S : HUSite m)
    {K L : HUPresheaf S} (i : K ≅ L) :
    IsSheaf m S.cat S.topology K.code ↔
    IsSheaf m S.cat S.topology L.code := by
  exact ⟨represented_sheaf_of_iso S i,
    represented_sheaf_of_iso S i.symm⟩

end MLEST.HUInfinity.ChangeOfSite
