import MLEST.HUInfinity.ChangeOfSiteMatchingTransport

/-!
# Stage 15B: reverse transport of represented matching families

The goal is the converse of `sheaf_total_of_sheaf`, with proof terms for
*arbitrary first-membership HU matching-family labels* on the element site.
Every new matching graph is supplied by bounded fixed-parameter comprehension.

This is uncompiled Lean source; elaboration remains necessary.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- A represented lifted arrow whose target is the chosen section `(c,x)`.
    Returns the restriction and all three primitive ordered-pair codes. -/
theorem element_lift_for_base (S : HUSite m) (F : HUPresheaf S)
    {c d u x o : A} (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x) (hu : Hom m S.cat d c u) :
    ∃ (xu a od : A), (F.code.read m).act u x xu ∧
      Pair1 m u x a ∧ Pair1 m d xu od ∧
      Hom m (categoryOfElementsSite S F).cat od o a := by
  obtain ⟨xu, hact, _⟩ := F.valid.law.total d c u x hu hx
  obtain ⟨a, hpa⟩ := exists_pair S.theory.1.2.1 u x
  obtain ⟨od, hpd⟩ := exists_pair S.theory.1.2.1 d xu
  have hE : Hom m (categoryOfElementsSite S F).cat od o a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od o a
    exact element_hom_of_pair S F (canonicalElementSiteLabels S F).graph
      hpa hpd hpo hu hx hact
  exact ⟨xu, a, od, hact, hpa, hpd, hE⟩

/-- A section of an element-site matching family at the canonical lift
    has exactly the expected base restriction as its index. -/
theorem element_matching_restriction_index (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o t q d u a y xu : A}
    (hpo : Pair1 m c x o)
    (hpa : Pair1 m u x a)
    (hact : (F.code.read m).act u x xu)
    (hu : Hom m S.cat d c u)
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q)
    (hqa : FirstGraph2 m q a y) :
    ∃ od, Pair1 m d xu od ∧ (G.code.read m).fib od y := by
  obtain ⟨od, hE, hGy⟩ := (matching_read_typed hq hqa).2
  obtain ⟨d', c', u', x', xu', hpa', hpd', hpo', hu', hact'⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph hE
  obtain ⟨huEq, hxEq⟩ := pair_coordinates hpa' hpa
  subst u'
  subst x'
  have hc : c' = c := (pair_coordinates hpo' hpo).1
  subst c'
  obtain ⟨hd, _⟩ := hom_ends S.laws hu' hu
  subst d'
  have hxu : xu' = xu := act_unique F.valid.law hact' hact
  subst xu'
  exact ⟨od, hpd', hGy⟩

/-- The first clause of the transported matching-family law. -/
theorem element_to_total_matching_typed (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o s t q r : A}
    (hpo : Pair1 m c x o)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q)
    (hr : Rep m 1 r (fun p => ∃ u z, Pair1 m u z p ∧
      ElementToTotalMatchingRel S F G x q u z)) :
    ∀ p, m 1 p r → ∃ u z, Pair1 m u z p ∧ m 1 u s ∧
      ∃ d, Hom m S.cat d c u ∧
        ((sliceTotalPresheaf S F G).code.read m).fib d z := by
  intro p hp
  obtain ⟨u, z, hpair, xu, y, a, hFact, hpa, hqa, hpz⟩ := (hr p).mp hp
  have hat : m 1 a t := (matching_read_typed hq hqa).1
  obtain ⟨u', hpa', hus⟩ := (ht a).mp hat
  have huu : u' = u := (pair_coordinates hpa' hpa).1
  subst u'
  -- The matching-family section belongs to the fiber over the
  -- source of its represented element arrow.
  obtain ⟨od', hE, hGy⟩ := (matching_read_typed hq hqa).2
  obtain ⟨d, c', u₀, x₀, y₀, hpa₀, hpd₀, hpo₀, hu₀, hF₀⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph hE
  obtain ⟨heU, heX⟩ := pair_coordinates hpa₀ hpa
  subst u₀
  subst x₀
  have heC : c' = c := (pair_coordinates hpo₀ hpo).1
  subst c'
  have heY : y₀ = xu := act_unique F.valid.law hF₀ hFact
  subst y₀
  have hzG : (G.code.read m).fib od' y := hGy
  rw [sliceTotalPresheaf_read S F G]
  exact ⟨u, z, hpair, hus, d, hu₀,
    ⟨xu, y, od', hpz, hpd₀, (act_output S.laws F.valid.law hu₀ hFact).2, hzG⟩⟩

/-- For each base covering arrow u, a unique matched total section is
    obtained from the unique element-site value at the lift `(u,x)`. -/
theorem element_to_total_matching_total (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o s t q r : A} (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (hs : SieveOn m S.cat c s)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q)
    (hread : ∀ u z, FirstGraph2 m r u z ↔
      ElementToTotalMatchingRel S F G x q u z) :
    ∀ u, m 1 u s → ∃! z, FirstGraph2 m r u z := by
  intro u hus
  obtain ⟨_, d, hu⟩ := hs.typed u hus
  obtain ⟨xu, a, od, hFact, hpa, hpd, hE⟩ :=
    element_lift_for_base S F hpo hx hu
  have hat : m 1 a t := (ht a).mpr ⟨u, hpa, hus⟩
  obtain ⟨y, hqa, _⟩ := hq.total a hat
  obtain ⟨z, hpz⟩ := exists_pair S.theory.1.2.1 xu y
  refine ⟨z, (hread u z).mpr ⟨xu, y, a, hFact, hpa, hqa, hpz⟩, ?_⟩
  intro z' hz'
  obtain ⟨xu', y', a', hFact', hpa', hqa', hpz'⟩ := (hread u z').mp hz'
  have hxu : xu' = xu := act_unique F.valid.law hFact' hFact
  subst xu'
  have ha : a' = a := pair_code_unique S.theory.1.1.ext1 hpa' hpa
  subst a'
  have hy : y' = y := matching_read_unique hq hqa' hqa
  subst y'
  exact pair_code_unique S.theory.1.1.ext1 hpz' hpz

/-- Compatibility is transported by the already-proved law for tagged
    dependent sums, using the exact composition of element arrows. -/
theorem element_to_total_matching_compatible (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o s t q r : A}
    (hpo : Pair1 m c x o) (hx : (F.code.read m).fib c x)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q)
    (hread : ∀ u z, FirstGraph2 m r u z ↔
      ElementToTotalMatchingRel S F G x q u z) :
    ∀ d e u v w z z', Hom m S.cat d c u → Hom m S.cat e d v →
      Co m S.cat u v w → m 1 u s → FirstGraph2 m r u z →
      ((sliceTotalPresheaf S F G).code.read m).act v z z' →
        FirstGraph2 m r w z' := by
  intro d e u v w z z' hu hv hw hus hrz hKact
  obtain ⟨xu, y, a, hFuxu, hpa, hqa, hpz⟩ := (hread u z).mp hrz
  have hKact' : SliceTotalActionRel S F G v z z' := by
    rw [sliceTotalPresheaf_read S F G] at hKact
    exact hKact
  obtain ⟨xu', y₀, xv, y', b, hpz₀, hpz', hpb, hFxv, hGyy'⟩ := hKact'
  obtain ⟨hxue, hye⟩ := pair_coordinates hpz₀ hpz
  subst xu'
  subst y₀
  obtain ⟨wa, hpwa⟩ := exists_pair S.theory.1.2.1 w x
  obtain ⟨od, hEod⟩ := exists_pair S.theory.1.2.1 d xu
  have hEa : Hom m (categoryOfElementsSite S F).cat od o a :=
    element_hom_of_pair S F (canonicalElementSiteLabels S F).graph
      hpa hEod hpo hu hx hFuxu
  have hEoe : ∃ oe, Hom m (categoryOfElementsSite S F).cat oe od b := by
    obtain ⟨oe, hpoe⟩ := exists_pair S.theory.1.2.1 e xv
    have hE : Hom m (categoryOfElementsSite S F).cat oe od b := by
      change Hom m (canonicalElementSiteLabels S F).graph.fields oe od b
      exact element_hom_of_pair S F (canonicalElementSiteLabels S F).graph
        hpb hpoe hEod hv
        (act_output S.laws F.valid.law hu hFuxu).2 hFxv
    exact ⟨oe, hE⟩
  obtain ⟨oe, hEoe⟩ := hEoe
  have hEcomp : Co m (categoryOfElementsSite S F).cat a b wa := by
    change Graph3 m (canonicalElementSiteLabels S F).graph.fields.comp a b wa
    exact element_comp_intro S F (canonicalElementSiteLabels S F).graph
      hpa hpb hpwa hv hu hw hFuxu
  have hat : m 1 a t := (ht a).mpr ⟨u, hpa, hus⟩
  have hqwa : FirstGraph2 m q wa y' :=
    hq.compatible od oe a b wa y y' hEa hEoe hEcomp hat hqa hGyy'
  have hFactw : (F.code.read m).act w x xv :=
    F.valid.law.comp u v w x xu xv hw hFuxu hFxv
  exact (hread w z').mpr ⟨xv, y', wa, hFactw, hpwa, hqwa, hpz'⟩

/-- Assemble the reverse transported HU matching family (not just its
    external pointwise function), with an exact graph readout. -/
theorem element_to_total_matching_law (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o s t q r : A} (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (hs : SieveOn m S.cat c s)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q)
    (hr : Rep m 1 r (fun p => ∃ u z, Pair1 m u z p ∧
      ElementToTotalMatchingRel S F G x q u z))
    (hread : ∀ u z, FirstGraph2 m r u z ↔
      ElementToTotalMatchingRel S F G x q u z) :
    Matching m S.cat (sliceTotalPresheaf S F G).code c s r := by
  constructor
  · exact hs
  · exact element_to_total_matching_typed S F G hpo ht hq hr
  · exact element_to_total_matching_total S F G hpo hx hs ht hq hread
  · exact element_to_total_matching_compatible S F G hpo hx ht hq hread


/-- Every covered, represented matching family on the element site
    transports to a represented matching family for the totalization.
    The topology identification is used to obtain a *base* covering
    sieve, and fixed comprehension produces the matching graph. -/
theorem element_matching_to_total_exists (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {o t q : A}
    (hcover : Covers m (categoryOfElementsSite S F).topology o t)
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q) :
    ∃ (c x s r : A),
      Pair1 m c x o ∧ (F.code.read m).fib c x ∧
      Covers m S.topology c s ∧ Rep m 1 t (LiftedSieveMember m s x) ∧
      Matching m S.cat (sliceTotalPresheaf S F G).code c s r ∧
      (∀ u z, FirstGraph2 m r u z ↔
        ElementToTotalMatchingRel S F G x q u z) := by
  have hcover' : ElementCoverRel S F o t :=
    (element_topology_label_read S F
      (canonicalElementSiteLabels S F).topology_exact o t).mp hcover
  obtain ⟨c, x, s, hpo, hx, hs, ht⟩ := hcover'
  obtain ⟨r, _hrHU, hr, hread⟩ :=
    element_to_total_graph_exists S F G hpo hx ht hq
  have hKmatch : Matching m S.cat
      (sliceTotalPresheaf S F G).code c s r :=
    element_to_total_matching_law S F G hpo hx
      (cover_typed S.topology_laws hs).2 ht hq hr hread
  exact ⟨c, x, s, r, hpo, hx, hs, ht, hKmatch, hread⟩

/-- A tagged total section gluing the reverse transported matching
    graph has first component with the same restrictions as the *original*
    base section x.  This uses the actual section codes, not a global
    elementwise map. -/
theorem reverse_gluing_first_coordinate_restrictions
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c x s q r z x' y : A}
    (hmatch : Matching m S.cat (sliceTotalPresheaf S F G).code c s r)
    (hread : ∀ u zz, FirstGraph2 m r u zz ↔
      ElementToTotalMatchingRel S F G x q u zz)
    (hz : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s r z)
    (hpz : Pair1 m x' y z) :
    ∀ d u xu, Hom m S.cat d c u → m 1 u s →
      (F.code.read m).act u x xu → (F.code.read m).act u x' xu := by
  intro d u xu hu hus hFact
  obtain ⟨zz, hrzz, _⟩ := hmatch.total u hus
  have hKact : ((sliceTotalPresheaf S F G).code.read m).act u z zz :=
    hz.2 u zz hus hrzz
  rw [sliceTotalPresheaf_read S F G] at hKact
  obtain ⟨x₀, y₀, x₁, y₁, a, hpz₀, hpzz, hpa, hFx', _hG⟩ := hKact
  have hx₀ : x₀ = x' := (pair_coordinates hpz₀ hpz).1
  subst x₀
  obtain ⟨xu₀, yu, a₀, hFx, hpa₀, hqa₀, hpzz₀⟩ :=
    (hread u zz).mp hrzz
  have hxu : xu₀ = xu := act_unique F.valid.law hFx hFact
  subst xu₀
  have hx₁ : x₁ = xu := (pair_coordinates hpzz hpzz₀).1
  subst x₁
  exact hFx'


/-- The separatedness of F pins down the first coordinate of every
    amalgamation of the reverse matching graph. -/
theorem reverse_gluing_first_coordinate_eq
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code)
    {c x s q r z x' y : A}
    (hx : (F.code.read m).fib c x)
    (hcover : Covers m S.topology c s)
    (hmatch : Matching m S.cat (sliceTotalPresheaf S F G).code c s r)
    (hread : ∀ u zz, FirstGraph2 m r u zz ↔
      ElementToTotalMatchingRel S F G x q u zz)
    (hz : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s r z)
    (hpz : Pair1 m x' y z) : x' = x := by
  have hz0 := hz.1
  rw [sliceTotalPresheaf_read S F G] at hz0
  obtain ⟨x₀, y₀, o, hpz₀, _hpo, hx₀, _hy⟩ := hz0
  have he : x₀ = x' := (pair_coordinates hpz₀ hpz).1
  subst x₀
  obtain ⟨qF, _hqFHU, hqF, hxG, hqread⟩ :=
    section_matching_exists S.theory S.laws S.arrows_hu F.valid
      (cover_typed S.topology_laws hcover).2 hx
  have hx'G : Amalgamates m S.cat F.code c s qF x' := by
    refine ⟨hx₀, ?_⟩
    intro u xu hus hqFu
    have hFact : (F.code.read m).act u x xu := ((hqread u xu).mp hqFu).2
    obtain ⟨_, d, hu⟩ := hqF.sieve.typed u hus
    exact reverse_gluing_first_coordinate_restrictions S F G
      hmatch hread hz hpz d u xu hu hus hFact
  exact (sheaf_isSeparated hF) c s qF hcover hqF x' x hx'G hxG


/-- Once the first coordinate has been identified with x, gluing the
    transported total-family graph is exactly gluing the original
    represented element-site matching family. -/
theorem reverse_total_glue_gives_element_glue
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o s t q r z y : A}
    (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (hs : SieveOn m S.cat c s)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q)
    (hread : ∀ u zz, FirstGraph2 m r u zz ↔
      ElementToTotalMatchingRel S F G x q u zz)
    (hz : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s r z)
    (hpz : Pair1 m x y z) :
    Amalgamates m (categoryOfElementsSite S F).cat G.code o t q y := by
  have hGfib : (G.code.read m).fib o y := by
    have hKfib := hz.1
    rw [sliceTotalPresheaf_read S F G] at hKfib
    obtain ⟨x', y', o', hpz', hpo', _hF, hG⟩ := hKfib
    obtain ⟨heX, heY⟩ := pair_coordinates hpz' hpz
    subst x'
    subst y'
    have heO : o' = o := pair_code_unique S.theory.1.1.ext1 hpo' hpo
    subst o'
    exact hG
  refine ⟨hGfib, ?_⟩
  intro a ya hat hqa
  obtain ⟨u, hpa, hus⟩ := (ht a).mp hat
  obtain ⟨_, d, hu⟩ := hs.typed u hus
  obtain ⟨xu, hFact, _⟩ := F.valid.law.total d c u x hu hx
  obtain ⟨zu, hpzu⟩ := exists_pair S.theory.1.2.1 xu ya
  have hru : FirstGraph2 m r u zu :=
    (hread u zu).mpr ⟨xu, ya, a, hFact, hpa, hqa, hpzu⟩
  have hKact : ((sliceTotalPresheaf S F G).code.read m).act u z zu :=
    hz.2 u zu hus hru
  rw [sliceTotalPresheaf_read S F G] at hKact
  obtain ⟨x₀, y₀, x₁, y₁, b, hpz₀, hpzu₀, hpb, hF, hG⟩ := hKact
  obtain ⟨heX, heY⟩ := pair_coordinates hpz₀ hpz
  subst x₀
  subst y₀
  obtain ⟨heXu, heYa⟩ := pair_coordinates hpzu₀ hpzu
  subst x₁
  subst y₁
  have heB : b = a := pair_code_unique S.theory.1.1.ext1 hpb hpa
  subst b
  exact hG

/-- A gluing section upstairs provides a tagged gluing section
    downstairs. This is the second essential implication for uniqueness. -/
theorem reverse_element_glue_gives_total_glue
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c x o s t q r z y : A}
    (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hread : ∀ u zz, FirstGraph2 m r u zz ↔
      ElementToTotalMatchingRel S F G x q u zz)
    (hy : Amalgamates m (categoryOfElementsSite S F).cat G.code o t q y)
    (hpz : Pair1 m x y z) :
    Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s r z := by
  constructor
  · rw [sliceTotalPresheaf_read S F G]
    exact ⟨x, y, o, hpz, hpo, hx, hy.1⟩
  · intro u zu hus hru
    obtain ⟨xu, yu, a, hFact, hpa, hqa, hpzu⟩ := (hread u zu).mp hru
    have hat : m 1 a t := (ht a).mpr ⟨u, hpa, hus⟩
    have hGact : (G.code.read m).act a y yu := hy.2 a yu hat hqa
    rw [sliceTotalPresheaf_read S F G]
    exact ⟨x, y, xu, yu, a, hpz, hpzu, hpa, hFact, hGact⟩

/-- Reverse sheaf preservation for ACTUAL represented matching families.
    The only extra assumption is that the base F is a sheaf; it is used
    in the first-coordinate separation argument. -/
theorem sheaf_element_of_sheaf_total
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code)
    (hK : IsSheaf m S.cat S.topology (sliceTotalPresheaf S F G).code) :
    IsSheaf m (categoryOfElementsSite S F).cat
      (categoryOfElementsSite S F).topology G.code := by
  intro o t q hcover hq
  obtain ⟨c, x, s, r, hpo, hx, hs, ht, hmatch, hread⟩ :=
    element_matching_to_total_exists S F G hcover hq
  obtain ⟨z, hz, hzUnique⟩ := hK c s r hs hmatch
  have hKfib := hz.1
  rw [sliceTotalPresheaf_read S F G] at hKfib
  obtain ⟨x', y, o', hpz', hpo', _hx', _hy⟩ := hKfib
  have hxx : x' = x := reverse_gluing_first_coordinate_eq
    S F G hF hx hs hmatch hread hz hpz'
  subst x'
  have hy : Amalgamates m (categoryOfElementsSite S F).cat G.code o t q y :=
    reverse_total_glue_gives_element_glue S F G hpo hx
      (cover_typed S.topology_laws hs).2 ht hq hread hz hpz'
  refine ⟨y, hy, ?_⟩
  intro y' hy'
  obtain ⟨z', hpz''⟩ := exists_pair S.theory.1.2.1 x y'
  have hz' : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s r z' :=
    reverse_element_glue_gives_total_glue S F G hpo hx ht hread hy' hpz''
  have hEq : z' = z := hzUnique z' hz'
  have hYeq : y' = y := (pair_coordinates (hEq ▸ hpz'') hpz').2
  exact hYeq

/-- Exact equivalence of the represented sheaf conditions under
    HU-coded dependent sum. All quantified families remain literal
    grade-one represented matching graphs. -/
theorem represented_sheaf_condition_iff
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code) :
    IsSheaf m (categoryOfElementsSite S F).cat
      (categoryOfElementsSite S F).topology G.code ↔
    IsSheaf m S.cat S.topology (sliceTotalPresheaf S F G).code := by
  exact ⟨sheaf_total_of_sheaf S F G hF,
    sheaf_element_of_sheaf_total S F G hF⟩

end MLEST.HUInfinity.ChangeOfSite
