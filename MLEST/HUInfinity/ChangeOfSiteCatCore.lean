import MLEST.HUInfinity.ChangeOfSiteRepresented

/-!
# Category of elements: represented composition core (stage 6)

All statements below refer to the ORIGINAL grade-two graph fields,
not to an external Sigma-type category.  In particular, theorems
`element_comp_no_junk` and `element_comp_total_unique` discharge the
fourth and fifth conjuncts of `CatLaws` for those graph fields.

The module relies on the existing MLEST fixed-container comprehension,
first-membership pair algebra, old `CatLaws`, and presheaf `PshLaw`.
It adds no axioms or `sorry`.

IMPORTANT: this source has not been checked by the Lean kernel in this
runtime.  It must be compiled before any declaration can be called verified.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- An explicit represented arrow above any base arrow with a supplied
codomain section. The restriction produces the source section. -/
theorem element_arrow_over (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {d c u x : A}
    (hu : Hom m S.cat d c u) (hx : (F.code.read m).fib c x) :
    ∃ (a od oc y : A),
      Pair1 m u x a ∧ Pair1 m d y od ∧ Pair1 m c x oc ∧
      m 2 a E.fields.arrows ∧
      Graph2 m E.fields.source a od ∧
      Graph2 m E.fields.target a oc := by
  obtain ⟨y, hy, _⟩ := F.valid.law.total d c u x hu hx
  have hfy : (F.code.read m).fib d y :=
    (act_output S.laws F.valid.law hu hy).2
  obtain ⟨a, hpa⟩ := exists_pair S.theory.1.2.1 u x
  obtain ⟨od, hpd⟩ := exists_pair S.theory.1.2.1 d y
  obtain ⟨oc, hpc⟩ := exists_pair S.theory.1.2.1 c x
  have har : m 2 a E.fields.arrows :=
    (E.arrows_exact a).mpr ⟨u, x, hpa, c, hu.2, hx⟩
  have hdo : m 2 od E.fields.objects :=
    (E.objects_exact od).mpr ⟨d, y, hpd, hfy⟩
  have hco : m 2 oc E.fields.objects :=
    (E.objects_exact oc).mpr ⟨c, x, hpc, hx⟩
  have hs : Graph2 m E.fields.source a od :=
    (element_source_read S F E a od).mpr
      ⟨har, hdo, u, x, d, y, hpa, hpd, hu.1, hy⟩
  have ht : Graph2 m E.fields.target a oc :=
    (element_target_read S F E a oc).mpr
      ⟨har, hco, u, x, c, hpa, hpc, hu.2⟩
  exact ⟨a, od, oc, y, hpa, hpd, hpc, har, hs, ht⟩

/-- A composable pair of original arrows, with a restriction equation,
produces exactly the claimed represented composite element arrow. -/
theorem element_comp_intro (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F)
    {a d c v y u x w g f h : A}
    (hg : Pair1 m v y g) (hf : Pair1 m u x f)
    (hh : Pair1 m w y h)
    (hu : Hom m S.cat a d u) (hv : Hom m S.cat d c v)
    (hw : Co m S.cat v u w)
    (hy : (F.code.read m).act v y x) :
    Graph3 m E.fields.comp g f h := by
  have hxy := act_output S.laws F.valid.law hv hy
  have hwh : Hom m S.cat a c w := co_hom S.laws hu hv hw
  have hgm : m 2 g E.fields.arrows :=
    (E.arrows_exact g).mpr ⟨v, y, hg, c, hv.2, hxy.1⟩
  have hfm : m 2 f E.fields.arrows :=
    (E.arrows_exact f).mpr ⟨u, x, hf, d, hu.2, hxy.2⟩
  have hhm : m 2 h E.fields.arrows :=
    (E.arrows_exact h).mpr ⟨w, y, hh, c, hwh.2, hxy.1⟩
  exact (element_comp_read S F E g f h).mpr
    ⟨hgm, hfm, hhm, v, y, u, x, w, hg, hf, hh, hw, hy⟩

/-- Every composite relation member has the correct composable endpoints;
this discharges clause four of `CatLaws`. -/
theorem element_comp_no_junk (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    ∀ p, m 2 p E.fields.comp → ∃ g f h,
      Triple1 m g f h p ∧
      Composable m E.fields g f ∧ m 2 h E.fields.arrows := by
  intro p hp
  obtain ⟨g, f, h, htrip, hrel⟩ := (E.comp_exact p).mp hp
  obtain ⟨hgm, hfm, hhm, v, y, u, x, w,
    hgp, hfp, hhp, hco, hact⟩ := hrel
  obtain ⟨a, c, hv, _, _⟩ := F.valid.law.typedAct v y x hact
  obtain ⟨_, _, mid, htf, hsg⟩ := (co_exact S.laws hco).1
  have hma : mid = a := graph_functional S.laws.1 hsg hv.1
  subst mid
  obtain ⟨obj, hobjpair⟩ := exists_pair S.theory.1.2.1 a x
  have hxfib : (F.code.read m).fib a x :=
    (act_output S.laws F.valid.law hv hact).2
  have hobj : m 2 obj E.fields.objects :=
    (E.objects_exact obj).mpr ⟨a, x, hobjpair, hxfib⟩
  have hsource : Graph2 m E.fields.source g obj :=
    (element_source_read S F E g obj).mpr
      ⟨hgm, hobj, v, y, a, x, hgp, hobjpair, hv.1, hact⟩
  have htarget : Graph2 m E.fields.target f obj :=
    (element_target_read S F E f obj).mpr
      ⟨hfm, hobj, u, x, a, hfp, hobjpair, htf⟩
  exact ⟨g, f, h, htrip,
    ⟨hgm, hfm, obj, htarget, hsource⟩, hhm⟩

/-- The composition relation is total and functional on its actual
represented composable pairs. This is clause five of `CatLaws`. -/
theorem element_comp_total_unique (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    ∀ g f, Composable m E.fields g f →
      ∃! h, m 2 h E.fields.arrows ∧ Graph3 m E.fields.comp g f h := by
  intro g f hc
  obtain ⟨hgm, hfm, obj, htarget, hsource⟩ := hc
  obtain ⟨v, y, hgp, c, hvt, hyfib⟩ := (E.arrows_exact g).mp hgm
  obtain ⟨u, x, hfp, d, hut, hxfib⟩ := (E.arrows_exact f).mp hfm
  obtain ⟨_, _, v', y', e, z, hgp', hobj', hvs', hact'⟩ :=
    (element_source_read S F E g obj).mp hsource
  obtain ⟨_, _, u', x', d', hfp', hobj'', hut'⟩ :=
    (element_target_read S F E f obj).mp htarget
  have hge := pair_coordinates hgp hgp'
  have hfe := pair_coordinates hfp hfp'
  have hpe := pair_coordinates hobj'' hobj'
  have hvee : v = v' := hge.1
  have hyee : y = y' := hge.2
  have huee : u = u' := hfe.1
  have hxee : x = x' := hfe.2
  have hdee : d' = e := hpe.1
  have hzee : x' = z := hpe.2
  subst v'
  subst y'
  subst u'
  subst x'
  subst e
  subst z
  have hd : d = d' := graph_functional S.laws.2.1 hut hut'
  subst d'
  have hvar : m 2 u S.cat.arrows := (graph_endpoints S.laws.2.1 hut).1
  obtain ⟨a, hs, _⟩ := S.laws.1.2 u hvar
  have hu : Hom m S.cat a d u := ⟨hs.2, hut⟩
  have hv : Hom m S.cat d c v := ⟨hvs', hvt⟩
  obtain ⟨w, hw, hwh⟩ := co_exists S.laws hu hv
  obtain ⟨h, hhp⟩ := exists_pair S.theory.1.2.1 w y
  have hcomp : Graph3 m E.fields.comp g f h :=
    element_comp_intro S F E hgp hfp hhp hu hv hw hact'
  have hmem : m 2 h E.fields.arrows :=
    (E.arrows_exact h).mpr
      ⟨w, y, hhp, c, hwh.2, (act_output S.laws F.valid.law hv hact').1⟩
  refine ⟨h, ⟨hmem, hcomp⟩, ?_⟩
  intro h' hh'
  obtain ⟨_, _, _, v', y', u', x', w',
    hgp', hfp', hhp', hco', _⟩ :=
    (element_comp_read S F E g f h').mp hh'.2
  have hge' := pair_coordinates hgp hgp'
  have hfe' := pair_coordinates hfp hfp'
  have hv' : v = v' := hge'.1
  have hy' : y = y' := hge'.2
  have hu' : u = u' := hfe'.1
  subst v'
  subst y'
  subst u'
  have hw' : w = w' := co_unique S.laws hw hco'
  subst w'
  exact (pair_code_unique S.theory.1.1.ext1 hhp hhp').symm

/-- Five of the ten category-law clauses for the actual HU graph fields
are now supplied by separate proof scripts, rather than by postulation. -/
theorem element_site_first_five_cat_laws (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    MapOn m E.graph.fields.source E.graph.fields.arrows E.graph.fields.objects ∧
    MapOn m E.graph.fields.target E.graph.fields.arrows E.graph.fields.objects ∧
    MapOn m E.graph.fields.ident E.graph.fields.objects E.graph.fields.arrows ∧
    (∀ p, m 2 p E.graph.fields.comp → ∃ g f h,
      Triple1 m g f h p ∧ Composable m E.graph.fields g f ∧
      m 2 h E.graph.fields.arrows) ∧
    (∀ g f, Composable m E.graph.fields g f →
      ∃! h, m 2 h E.graph.fields.arrows ∧
        Graph3 m E.graph.fields.comp g f h) := by
  exact ⟨element_source_map S F E.graph,
    element_target_map S F E.graph,
    element_ident_map S F E.graph,
    element_comp_no_junk S F E.graph,
    element_comp_total_unique S F E.graph⟩

end MLEST.HUInfinity.ChangeOfSite
