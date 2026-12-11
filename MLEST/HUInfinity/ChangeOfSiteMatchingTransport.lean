import MLEST.HUInfinity.ChangeOfSiteSliceEquivalence
import MLEST.HUInfinity.SheafMorphisms

/-!
# Stage 15A: represented matching-family transport

Every construction below returns an ACTUAL first-membership HU graph label.
The formulas use the fixed represented input graph and existing pair labels;
there is no quantification over external families of sections.

The target sheaf-preservation proof uses these labels, and must additionally
check Matching-compatible and amalgamation equivalences. No new axiom or
``sorry`` is introduced here. SOURCE CANDIDATE, not kernel checked.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- Given a matching family for the totalized presheaf, map it through
    the represented first-coordinate projection. -/
theorem total_matching_projection (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q : A} (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q) :
    ∃ qF, HU m qF ∧ Matching m S.cat F.code c s qF ∧
      (∀ u x, FirstGraph2 m qF u x ↔
        MappedMatchingRead m S.cat (sliceTotalProjection S F G).val c q u x) := by
  exact matching_map_exists S.theory S.laws S.arrows_hu
    (sliceTotalPresheaf S F G).valid F.valid
    (sliceTotalProjection S F G).property hq

/-- Gluing the projected matching graph forces the first coordinate of
    every totalized matching section to be a restriction of the glued
    base section.  This is the bridge needed for a genuine matching family
    on the category of elements. -/
theorem projected_matching_restriction
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q qF x d u z xu y : A}
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (hRead : ∀ a v, FirstGraph2 m qF a v ↔
      MappedMatchingRead m S.cat (sliceTotalProjection S F G).val c q a v)
    (hx : Amalgamates m S.cat F.code c s qF x)
    (hu : Hom m S.cat d c u)
    (hqz : FirstGraph2 m q u z)
    (hpz : Pair1 m xu y z) : (F.code.read m).act u x xu := by
  have hz : SliceTotalFiberRel S F G d z := by
    have hz' := (matching_read_at S.laws hq hu hqz).2
    rw [sliceTotalPresheaf_read S F G] at hz'
    exact hz'
  have hproj : Ter m 2 (sliceTotalProjection S F G).val d z xu :=
    (sliceTotalProjection_read S F G d z xu).mpr ⟨hz, y, hpz⟩
  have hqF : FirstGraph2 m qF u xu :=
    (hRead u xu).mpr ⟨d, z, hu, hqz, hproj⟩
  exact hx.2 u xu (matching_read_typed hq hqz).1 hqF

/-- Naturality sends any amalgamation to an amalgamation of the
    represented matching-image graph.  This is the exact natural-map
    transport statement used for uniqueness in the slice. -/
theorem natural_map_glues_matching_image (S : HUSite m)
    {K F : HUPresheaf S} (n : K ⟶ F)
    {c s q z x : A} (hq : Matching m S.cat K.code c s q)
    (hz : Amalgamates m S.cat K.code c s q z)
    (hn : Ter m 2 n.val c z x) :
    MappedAmalgamates m S.cat F.code n.val c q x := by
  refine ⟨(n.property.law.typed c z x hn).2, ?_⟩
  intro d u z_u x_u hu hq_u hnu
  have hKu : (K.code.read m).act u z z_u :=
    hz.2 u z_u (matching_read_typed hq hq_u).1 hq_u
  obtain ⟨x₁, hFact, _⟩ := F.valid.law.total d c u x hu
    (n.property.law.typed c z x hn).2
  have hnu₁ : Ter m 2 n.val d z_u x₁ :=
    n.property.law.natural d c u z z_u x x₁ hu hKu hn hFact
  have eq : x₁ = x_u := nat_unique n.property.law hnu₁ hnu
  exact eq ▸ hFact

/-- Untag a matching family of tagged total sections over base arrows.
    The index of an element arrow is always the *fixed* codomain section x. -/
def TotalToElementMatchingRel (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    (x q a y : A) : Prop :=
  ∃ u z xu, Pair1 m u x a ∧ FirstGraph2 m q u z ∧ Pair1 m xu y z

/-- Tag a matching family on the element site and reindex it along
    the base arrow u. Here x is a genuine section of F(c). -/
def ElementToTotalMatchingRel (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    (x q u z : A) : Prop :=
  ∃ xu y a, (F.code.read m).act u x xu ∧ Pair1 m u x a ∧
    FirstGraph2 m q a y ∧ Pair1 m xu y z

/-- The graph formula defining total-to-element transport is in the
    same bounded fixed-parameter comprehension fragment as the original
    sheafification development. -/
theorem total_to_element_fixed (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (x q : A) :
    FixedDefAt m 2 (fun p => ∃ a y, Pair1 m a y p ∧
      TotalToElementMatchingRel S F G x q a y) := by
  dsimp [TotalToElementMatchingRel]
  fo_fixed

/-- Reverse transport is likewise definable using only fixed inputs. -/
theorem element_to_total_fixed (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (x q : A) :
    FixedDefAt m 2 (fun p => ∃ u z, Pair1 m u z p ∧
      ElementToTotalMatchingRel S F G x q u z) := by
  dsimp [ElementToTotalMatchingRel]
  fo_fixed

/-- Coordinate-wise hereditary uniformity for the untagging relation.
    An actual matching graph on the totalization supplies the HU payload. -/
theorem total_to_element_coords (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x : A}
    (hx : (F.code.read m).fib c x)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q) :
    ∀ a y, TotalToElementMatchingRel S F G x q a y → HU m a ∧ HU m y := by
  intro a y h
  obtain ⟨u, z, xu, hpa, hqz, hpz⟩ := h
  obtain ⟨hs, d, _hu, hz⟩ := matching_read_typed hq hqz
  have hU : HU m u := hu_member2 S.arrows_hu (hq.sieve.typed u hs).1
  have hX : HU m x := presheaf_value_hu F.valid hx
  have hZ : HU m z :=
    presheaf_value_hu (sliceTotalPresheaf S F G).valid hz
  have hY : HU m y := (hu_pair_coordinates hZ hpz).2
  have L := S.theory.1.1.levels 2 le_rfl
  exact ⟨hu_pair L.comp L.uc S.theory.1.1.ext1 hU hX hpa, hY⟩

/-- Grade-two comprehension produces an actual first-membership matching
    *graph candidate* upstairs, not merely a metatheoretic function. -/
theorem total_to_element_graph_exists (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x : A} (hx : (F.code.read m).fib c x)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q) :
    ∃ r, HU m r ∧
      Rep m 1 r (fun p => ∃ a y, Pair1 m a y p ∧
        TotalToElementMatchingRel S F G x q a y) ∧
      (∀ a y, FirstGraph2 m r a y ↔
        TotalToElementMatchingRel S F G x q a y) := by
  obtain ⟨r, hrHU, hr, read⟩ := first_binary_code_exists S.theory
    (total_to_element_fixed S F G x q)
    (total_to_element_coords S F G hx hq)
  exact ⟨r, hrHU, hr, read⟩

/-- Coordinate-wise HU closure for the reverse transport. -/
theorem element_to_total_coords (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {o t q c x s : A} (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q) :
    ∀ u z, ElementToTotalMatchingRel S F G x q u z → HU m u ∧ HU m z := by
  intro u z hr
  obtain ⟨xu, y, a, hFact, hpa, hqay, hpz⟩ := hr
  have ha : m 1 a t := (matching_read_typed hq hqay).1
  obtain ⟨u', hpa', hus⟩ := (ht a).mp ha
  have huu : u' = u := (pair_coordinates hpa' hpa).1
  subst u'
  obtain ⟨d, c', hu, _hin, _hout⟩ := F.valid.law.typedAct u x xu hFact
  have hU : HU m u :=
    hu_member2 S.arrows_hu (graph_endpoints S.laws.1 hu.1).1
  have hXu : HU m xu :=
    presheaf_value_hu F.valid (act_output S.laws F.valid.law hu hFact).2
  have hY : HU m y := by
    obtain ⟨_, d, _, hGy⟩ := matching_read_typed hq hqay
    exact presheaf_value_hu G.valid hGy
  have L := S.theory.1.1.levels 2 le_rfl
  exact ⟨hU, hu_pair L.comp L.uc S.theory.1.1.ext1 hXu hY hpz⟩


/-- The reverse graph also exists as a literal HU code, with an exact
    first-extension readout.  This is the boundedness step that would be
    lost if arbitrary external functions were used instead of labels. -/
theorem element_to_total_graph_exists (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {o t q c x s : A} (hpo : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hq : Matching m (categoryOfElementsSite S F).cat G.code o t q) :
    ∃ r, HU m r ∧
      Rep m 1 r (fun p => ∃ u z, Pair1 m u z p ∧
        ElementToTotalMatchingRel S F G x q u z) ∧
      (∀ u z, FirstGraph2 m r u z ↔
        ElementToTotalMatchingRel S F G x q u z) := by
  obtain ⟨r, hrHU, hr, read⟩ := first_binary_code_exists S.theory
    (element_to_total_fixed S F G x q)
    (element_to_total_coords S F G hpo hx ht hq)
  exact ⟨r, hrHU, hr, read⟩


/-- The transported total-family matching graph has the correct typed
    domain and target; this is the first Matching clause (after the sieve). -/
theorem total_to_element_matching_typed (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x o t r : A}
    (hpo : Pair1 m c x o) (hx : (F.code.read m).fib c x)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hr : Rep m 1 r (fun p => ∃ a y, Pair1 m a y p ∧
      TotalToElementMatchingRel S F G x q a y))
    (hbase : ∀ d u z xu y, Hom m S.cat d c u →
      FirstGraph2 m q u z → Pair1 m xu y z → (F.code.read m).act u x xu) :
    ∀ p, m 1 p r → ∃ a y, Pair1 m a y p ∧ m 1 a t ∧
      ∃ od, Hom m (categoryOfElementsSite S F).cat od o a ∧
        (G.code.read m).fib od y := by
  intro p hp
  obtain ⟨a, y, hpair, u, z, xu, hpa, hqz, hpz⟩ := (hr p).mp hp
  obtain ⟨hus, d, hu, hz'⟩ := matching_read_typed hq hqz
  have hact : (F.code.read m).act u x xu := hbase d u z xu y hu hqz hpz
  obtain ⟨od, hpod⟩ := exists_pair S.theory.1.2.1 d xu
  have ha : Hom m (categoryOfElementsSite S F).cat od o a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od o a
    exact element_hom_of_pair S F (canonicalElementSiteLabels S F).graph
      hpa hpod hpo hu hx hact
  have hz : SliceTotalFiberRel S F G d z := by
    rw [sliceTotalPresheaf_read S F G] at hz'
    exact hz'
  obtain ⟨xu', y', od', hpz', hpod', _hFx', hGy'⟩ := hz
  obtain ⟨hxx, hyy⟩ := pair_coordinates hpz hpz'
  subst xu'
  subst y'
  have hod : od' = od := pair_code_unique S.theory.1.1.ext1 hpod' hpod
  subst od'
  exact ⟨a, y, hpair, (ht a).mpr ⟨u, hpa, hus⟩, od, ha, hGy'⟩

/-- The transported graph is total and functional on the lifted sieve.
    The pair coding makes uniqueness immediate from uniqueness downstairs. -/
theorem total_to_element_matching_total (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x t r : A}
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hread : ∀ a y, FirstGraph2 m r a y ↔
      TotalToElementMatchingRel S F G x q a y) :
    ∀ a, m 1 a t → ∃! y, FirstGraph2 m r a y := by
  intro a hat
  obtain ⟨u, hpa, hus⟩ := (ht a).mp hat
  obtain ⟨z, hqz, _⟩ := hq.total u hus
  obtain ⟨d, hu⟩ := (hq.sieve.typed u hus).2
  have hz : SliceTotalFiberRel S F G d z := by
    have hz' := (matching_read_at S.laws hq hu hqz).2
    rw [sliceTotalPresheaf_read S F G] at hz'
    exact hz'
  obtain ⟨xu, y, od, hpz, hpod, hF, hG⟩ := hz
  refine ⟨y, (hread a y).mpr ⟨u, z, xu, hpa, hqz, hpz⟩, ?_⟩
  intro y' hy'
  obtain ⟨u', z', xu', hpa', hqz', hpz'⟩ := (hread a y').mp hy'
  have he : u' = u := (pair_coordinates hpa' hpa).1
  subst u'
  have he' : z' = z := matching_read_unique hq hqz' hqz
  subst z'
  exact (pair_coordinates hpz' hpz).2


/-- Compatibility of the transported matching family.  A lifted arrow
    `a=(u,x)` followed by `b=(v,F(u)(x))` projects to the base composite
    `u∘v`; the original matching family supplies the required value. -/
theorem total_to_element_matching_compatible (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x t r o : A}
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hread : ∀ a y, FirstGraph2 m r a y ↔
      TotalToElementMatchingRel S F G x q a y)
    (hbase : ∀ d u z xu y, Hom m S.cat d c u →
      FirstGraph2 m q u z → Pair1 m xu y z → (F.code.read m).act u x xu) :
    ∀ od oe a b w y y',
      Hom m (categoryOfElementsSite S F).cat od o a →
      Hom m (categoryOfElementsSite S F).cat oe od b →
      Co m (categoryOfElementsSite S F).cat a b w →
      m 1 a t → FirstGraph2 m r a y →
      (G.code.read m).act b y y' → FirstGraph2 m r w y' := by
  intro od oe a b w y y' ha hb hw hat hqy hGact
  obtain ⟨u, z, xu, hpa, hqz, hpz⟩ := (hread a y).mp hqy
  obtain ⟨hus, d, hu, hKz⟩ := matching_read_typed hq hqz
  have hFuxu : (F.code.read m).act u x xu :=
    hbase d u z xu y hu hqz hpz
  have hcomp : Graph3 m (canonicalElementSiteLabels S F).graph.fields.comp a b w := by
    change Graph3 m (categoryOfElementsSite S F).cat.comp a b w at hw
    exact hw
  obtain ⟨_, _, _, u', x', v, xsrc, wbase, hpa', hpb, hpw,
    hCo, hFuxsrc⟩ :=
    (element_comp_read S F (canonicalElementSiteLabels S F).graph a b w).mp hcomp
  obtain ⟨hu', hx'⟩ := pair_coordinates hpa' hpa
  subst u'
  subst x'
  have hsrc : xsrc = xu := act_unique F.valid.law hFuxsrc hFuxu
  subst xsrc
  obtain ⟨_, hvtyped, mid, htv, hsu⟩ := (co_exact S.laws hCo).1
  have hmid : mid = d := graph_functional S.laws.1 hsu hu.1
  subst mid
  obtain ⟨e, hse, _⟩ := S.laws.1.2 v hvtyped
  have hv : Hom m S.cat e d v := ⟨hse.2, htv⟩
  have hxu : (F.code.read m).fib d xu :=
    (act_output S.laws F.valid.law hu hFuxu).2
  obtain ⟨xv, hFxv, _⟩ := F.valid.law.total e d v xu hv hxu
  obtain ⟨z', hpz'⟩ := exists_pair S.theory.1.2.1 xv y'
  have hKact : ((sliceTotalPresheaf S F G).code.read m).act v z z' := by
    rw [sliceTotalPresheaf_read S F G]
    exact ⟨xu, y, xv, y', b, hpz, hpz', hpb, hFxv, hGact⟩
  have hqz' : FirstGraph2 m q wbase z' :=
    hq.compatible d e u v wbase z z' hu hv hCo hus hqz hKact
  exact (hread w y').mpr ⟨wbase, z', xv, hpw, hqz', hpz'⟩

/-- A genuine Matching predicate on the represented element site, built
    from the first-membership graph produced by bounded comprehension. -/
theorem total_to_element_matching_law (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x o t r : A}
    (hpo : Pair1 m c x o) (hx : (F.code.read m).fib c x)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hr : Rep m 1 r (fun p => ∃ a y, Pair1 m a y p ∧
      TotalToElementMatchingRel S F G x q a y))
    (hread : ∀ a y, FirstGraph2 m r a y ↔
      TotalToElementMatchingRel S F G x q a y)
    (hbase : ∀ d u z xu y, Hom m S.cat d c u →
      FirstGraph2 m q u z → Pair1 m xu y z → (F.code.read m).act u x xu) :
    Matching m (categoryOfElementsSite S F).cat G.code o t r := by
  constructor
  · change SieveOn m (canonicalElementSiteLabels S F).graph.fields o t
    exact lifted_sieve_is_sieve S F (canonicalElementSiteLabels S F).graph
      hpo hx hq.sieve ht
  · exact total_to_element_matching_typed S F G hpo hx hq ht hr hbase
  · exact total_to_element_matching_total S F G hq ht hread
  · exact total_to_element_matching_compatible S F G hq ht hread hbase


/-- Project, glue in F, and then construct a genuinely represented
    matching family on the category of elements.  The assertion includes
    the exact first-graph readout, not merely existence of some matching. -/
theorem projected_glue_lifted_matching_exists
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code)
    {c s q : A} (hs : Covers m S.topology c s)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q) :
    ∃ (qF x o t r : A),
      Matching m S.cat F.code c s qF ∧
      (∀ u xu, FirstGraph2 m qF u xu ↔
        MappedMatchingRead m S.cat (sliceTotalProjection S F G).val c q u xu) ∧
      Amalgamates m S.cat F.code c s qF x ∧
      Pair1 m c x o ∧
      Rep m 1 t (LiftedSieveMember m s x) ∧
      Covers m (categoryOfElementsSite S F).topology o t ∧
      Matching m (categoryOfElementsSite S F).cat G.code o t r ∧
      (∀ a y, FirstGraph2 m r a y ↔
        TotalToElementMatchingRel S F G x q a y) := by
  obtain ⟨qF, _hqFHU, hqF, hReadF⟩ :=
    total_matching_projection S F G hq
  obtain ⟨x, hx, _unique⟩ := hF c s qF hs hqF
  obtain ⟨o, hpo⟩ := exists_pair S.theory.1.2.1 c x
  obtain ⟨t, _htHU, ht⟩ :=
    lifted_sieve_exists S F (canonicalElementSiteLabels S F).graph
      hx.1 hq.sieve
  have hcover : Covers m (categoryOfElementsSite S F).topology o t := by
    change Covers m (canonicalElementSiteLabels S F).topology o t
    exact (element_topology_label_read S F
      (canonicalElementSiteLabels S F).topology_exact o t).mpr
        ⟨c, x, s, hpo, hx.1, hs, ht⟩
  obtain ⟨r, _hrHU, hr, hReadR⟩ :=
    total_to_element_graph_exists S F G hx.1 hq
  have hbase : ∀ d u z xu y, Hom m S.cat d c u →
      FirstGraph2 m q u z → Pair1 m xu y z →
      (F.code.read m).act u x xu := by
    intro d u z xu y hu hqz hpz
    exact projected_matching_restriction S F G hq hReadF hx hu hqz hpz
  have hrMatch : Matching m (categoryOfElementsSite S F).cat G.code o t r :=
    total_to_element_matching_law S F G hpo hx.1 hq ht hr hReadR hbase
  exact ⟨qF, x, o, t, r, hqF, hReadF, hx, hpo,
    ht, hcover, hrMatch, hReadR⟩


/-- The two glued coordinates form an actual glued section of the
    dependent sum, by compatibility of the transported matching graph. -/
theorem total_matching_amalgamation_from_coordinates
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q qF x o t r y z : A}
    (hpo : Pair1 m c x o)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (hReadF : ∀ u xu, FirstGraph2 m qF u xu ↔
      MappedMatchingRead m S.cat (sliceTotalProjection S F G).val c q u xu)
    (hx : Amalgamates m S.cat F.code c s qF x)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hReadR : ∀ a v, FirstGraph2 m r a v ↔
      TotalToElementMatchingRel S F G x q a v)
    (hy : Amalgamates m (categoryOfElementsSite S F).cat G.code o t r y)
    (hpz : Pair1 m x y z) :
    Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s q z := by
  constructor
  · rw [sliceTotalPresheaf_read S F G]
    exact ⟨x, y, o, hpz, hpo, hx.1, hy.1⟩
  · intro u z_u hus hqz
    obtain ⟨d, hu⟩ := (hq.sieve.typed u hus).2
    have hKzu : SliceTotalFiberRel S F G d z_u := by
      have hzu' := (matching_read_at S.laws hq hu hqz).2
      rw [sliceTotalPresheaf_read S F G] at hzu'
      exact hzu'
    obtain ⟨xu, yu, o', hpzu, hpo', hFxu, hGyu⟩ := hKzu
    have hFact : (F.code.read m).act u x xu :=
      projected_matching_restriction S F G hq hReadF hx hu hqz hpzu
    obtain ⟨a, hpa⟩ := exists_pair S.theory.1.2.1 u x
    have hat : m 1 a t := (ht a).mpr ⟨u, hpa, hus⟩
    have hGq : FirstGraph2 m r a yu :=
      (hReadR a yu).mpr ⟨u, z_u, xu, hpa, hqz, hpzu⟩
    have hGact : (G.code.read m).act a y yu := hy.2 a yu hat hGq
    rw [sliceTotalPresheaf_read S F G]
    exact ⟨x, y, xu, yu, a, hpz, hpzu, hpa, hFact, hGact⟩

/-- An amalgamation of the dependent-sum family projects to an
    amalgamation of its represented first-coordinate matching image. -/
theorem total_matching_projection_of_amalgamation
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q qF z x : A}
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (hReadF : ∀ u xu, FirstGraph2 m qF u xu ↔
      MappedMatchingRead m S.cat (sliceTotalProjection S F G).val c q u xu)
    (hz : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s q z)
    (hπ : Ter m 2 (sliceTotalProjection S F G).val c z x) :
    Amalgamates m S.cat F.code c s qF x := by
  have hMapped := natural_map_glues_matching_image S
    (sliceTotalProjection S F G) hq hz hπ
  exact (mapped_amalgamates_iff hq hReadF).mpr hMapped


/-- If a tagged total section glues downstairs and has fixed first
    coordinate x, its second coordinate glues the transported family on
    the element site. -/
theorem total_amalgamation_recovers_element_amalgamation
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c s q x o t r z y : A}
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hReadR : ∀ a v, FirstGraph2 m r a v ↔
      TotalToElementMatchingRel S F G x q a v)
    (hpo : Pair1 m c x o) (hpz : Pair1 m x y z)
    (hz : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s q z) :
    Amalgamates m (categoryOfElementsSite S F).cat G.code o t r y := by
  have hGfib : (G.code.read m).fib o y := by
    have hz' := hz.1
    rw [sliceTotalPresheaf_read S F G] at hz'
    obtain ⟨x', y', o', hpz', hpo', hFx', hGy'⟩ := hz'
    obtain ⟨hxx, hyy⟩ := pair_coordinates hpz' hpz
    subst x'
    subst y'
    have hoo : o' = o := pair_code_unique S.theory.1.1.ext1 hpo' hpo
    subst o'
    exact hGy'
  refine ⟨hGfib, ?_⟩
  intro a y_u hat hqr
  obtain ⟨u, z_u, xu, hpa, hqz, hpzu⟩ := (hReadR a y_u).mp hqr
  have hus : m 1 u s := (matching_read_typed hq hqz).1
  have hKact : ((sliceTotalPresheaf S F G).code.read m).act u z z_u :=
    hz.2 u z_u hus hqz
  rw [sliceTotalPresheaf_read S F G] at hKact
  obtain ⟨x₀, y₀, x₁, y₁, a₀, hpz₀, hpzu₀, hpa₀, _hFact, hGact⟩ := hKact
  obtain ⟨hx₀, hy₀⟩ := pair_coordinates hpz₀ hpz
  obtain ⟨hx₁, hy₁⟩ := pair_coordinates hpzu₀ hpzu
  have ha : a₀ = a := pair_code_unique S.theory.1.1.ext1
    (by simpa [hx₀] using hpa₀) hpa
  subst a₀
  subst y₀
  subst y₁
  exact hGact

/-- The underlying two-coordinate gluing is uniquely determined when
    both F and the element-site presheaf G are sheaves. -/
theorem total_matching_amalgamation_unique
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code)
    (hG : IsSheaf m (categoryOfElementsSite S F).cat
      (categoryOfElementsSite S F).topology G.code)
    {c s q qF x o t r y z : A}
    (hs : Covers m S.topology c s)
    (hpo : Pair1 m c x o)
    (hq : Matching m S.cat (sliceTotalPresheaf S F G).code c s q)
    (hqF : Matching m S.cat F.code c s qF)
    (hReadF : ∀ u xu, FirstGraph2 m qF u xu ↔
      MappedMatchingRead m S.cat (sliceTotalProjection S F G).val c q u xu)
    (hx : Amalgamates m S.cat F.code c s qF x)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hcover : Covers m (categoryOfElementsSite S F).topology o t)
    (hr : Matching m (categoryOfElementsSite S F).cat G.code o t r)
    (hReadR : ∀ a v, FirstGraph2 m r a v ↔
      TotalToElementMatchingRel S F G x q a v)
    (hy : Amalgamates m (categoryOfElementsSite S F).cat G.code o t r y)
    (hpz : Pair1 m x y z)
    {z' : A}
    (hz' : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s q z') :
    z' = z := by
  have hz0 := hz'.1
  rw [sliceTotalPresheaf_read S F G] at hz0
  obtain ⟨x', y', o', hpz', hpo', hFx', hGy'⟩ := hz0
  have hProj : Ter m 2 (sliceTotalProjection S F G).val c z' x' :=
    (sliceTotalProjection_read S F G c z' x').mpr
      ⟨⟨x', y', o', hpz', hpo', hFx', hGy'⟩, y', hpz'⟩
  have hx' : Amalgamates m S.cat F.code c s qF x' :=
    total_matching_projection_of_amalgamation S F G hq hReadF hz' hProj
  have hxx : x' = x :=
    (sheaf_isSeparated hF) c s qF hs hqF x' x hx' hx
  subst x'
  have hoo : o' = o := pair_code_unique S.theory.1.1.ext1 hpo' hpo
  subst o'
  have hy' : Amalgamates m (categoryOfElementsSite S F).cat G.code o t r y' :=
    total_amalgamation_recovers_element_amalgamation S F G hq ht hReadR
      hpo hpz' hz'
  have hyy : y' = y :=
    (sheaf_isSeparated hG) o t r hcover hr y' y hy' hy
  subst y'
  exact pair_code_unique S.theory.1.1.ext1 hpz' hpz


/-- First direction of the SHEAF change-of-site theorem, with no
    metatheoretic matching-family parameters: every graph in this proof is
    a represented member of the original MLEST carrier. -/
theorem sheaf_total_of_sheaf (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    (hF : IsSheaf m S.cat S.topology F.code)
    (hG : IsSheaf m (categoryOfElementsSite S F).cat
      (categoryOfElementsSite S F).topology G.code) :
    IsSheaf m S.cat S.topology (sliceTotalPresheaf S F G).code := by
  intro c s q hs hq
  obtain ⟨qF, x, o, t, r, hqF, hReadF, hx, hpo, ht, hcover, hr,
    hReadR⟩ := projected_glue_lifted_matching_exists S F G hF hs hq
  obtain ⟨y, hy, _unique⟩ := hG o t r hcover hr
  obtain ⟨z, hpz⟩ := exists_pair S.theory.1.2.1 x y
  have hz : Amalgamates m S.cat (sliceTotalPresheaf S F G).code c s q z :=
    total_matching_amalgamation_from_coordinates S F G hpo hq hReadF
      hx ht hReadR hy hpz
  exact ⟨z, hz, fun z' hz' =>
    total_matching_amalgamation_unique S F G hF hG hs hpo hq hqF
      hReadF hx ht hcover hr hReadR hy hpz hz'⟩

end MLEST.HUInfinity.ChangeOfSite
