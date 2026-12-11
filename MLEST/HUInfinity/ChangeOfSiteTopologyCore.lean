import MLEST.HUInfinity.ChangeOfSiteSieveReflection

/-!
# The first two Grothendieck topology laws for the represented element site

This file carries out the two unconditional site-topology obligations:
  1. every represented cover is a typed sieve;
  2. the maximal sieve at every represented object is a cover.

Pullback stability and local character are kept as explicit, separate
obligations. They are NOT assumptions of the grade-two label existence
result and are not claimed to have been discharged here.

Uncompiled source-level proof candidate; not kernel-certified.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- The exact lift of a base sieve is a sieve on the represented category
of elements; closure follows from the explicit composition readout. -/
theorem lifted_sieve_is_sieve (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o c x s t : A}
    (hp : Pair1 m c x o) (hx : (F.code.read m).fib c x)
    (hs : SieveOn m S.cat c s)
    (ht : Rep m 1 t (LiftedSieveMember m s x)) :
    SieveOn m E.fields o t := by
  constructor
  · intro a ha
    obtain ⟨u, hpa, hus⟩ := (ht a).mp ha
    obtain ⟨d, hu⟩ := (hs.typed u hus).2
    obtain ⟨y, hy, _⟩ := F.valid.law.total d c u x hu hx
    have hfy : (F.code.read m).fib d y :=
      (act_output S.laws F.valid.law hu hy).2
    obtain ⟨od, hpod⟩ := exists_pair S.theory.1.2.1 d y
    have har : m 2 a E.fields.arrows :=
      (E.arrows_exact a).mpr ⟨u, x, hpa, c, hu.2, hx⟩
    have htgt : Graph2 m E.fields.target a o :=
      (element_target_pair_iff S F E hpa hu.2 hx o).mpr hp
    have hsrc : Graph2 m E.fields.source a od :=
      (element_source_pair_iff S F E hpa hu hx od).mpr ⟨y, hpod, hy⟩
    exact ⟨har, od, ⟨hsrc, htgt⟩⟩
  · intro d e a b h had hbe hcomp ha
    obtain ⟨u, hpu, hus⟩ := (ht a).mp ha
    obtain ⟨_, _, _, u', x', v, y, w,
      hpu', _, hph, hco, _⟩ :=
      (element_comp_read S F E a b h).mp hcomp
    obtain ⟨hueq, hxeq⟩ := pair_coordinates hpu hpu'
    subst u'
    subst x'
    obtain ⟨d', hu⟩ := (hs.typed u hus).2
    obtain ⟨_, hvtyped, mid, htv, hsu⟩ := (co_exact S.laws hco).1
    have hmid : mid = d' := graph_functional S.laws.1 hsu hu.1
    subst mid
    obtain ⟨e', hse, _⟩ := S.laws.1.2 v hvtyped
    have hv : Hom m S.cat e' d' v := ⟨hse.2, htv⟩
    have hws : m 1 w s := hs.downward d' e' u v w hu hv hco hus
    exact (ht h).mpr ⟨w, hph, hws⟩

/-- The exact lift of a base maximal sieve is maximal at the element
object, including the equality of its represented first extension. -/
theorem lifted_sieve_is_maximal (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o c x s t : A}
    (hp : Pair1 m c x o) (hx : (F.code.read m).fib c x)
    (hs : MaximalSieve m S.cat c s)
    (ht : Rep m 1 t (LiftedSieveMember m s x)) :
    MaximalSieve m E.fields o t := by
  intro a
  constructor
  · intro ha
    obtain ⟨u, hpa, hus⟩ := (ht a).mp ha
    obtain ⟨hu, huTarget⟩ := (hs u).mp hus
    have har : m 2 a E.fields.arrows :=
      (E.arrows_exact a).mpr ⟨u, x, hpa, c, huTarget, hx⟩
    have htarget : Graph2 m E.fields.target a o :=
      (element_target_pair_iff S F E hpa huTarget hx o).mpr hp
    exact ⟨har, htarget⟩
  · rintro ⟨har, htarget⟩
    obtain ⟨_, _, u, y, c', hpa, hpo, huTarget⟩ :=
      (element_target_read S F E a o).mp htarget
    obtain ⟨hc, hy⟩ := pair_coordinates hp hpo
    subst c'
    subst y
    have hu : m 2 u S.cat.arrows :=
      (graph_endpoints S.laws.2.1 huTarget).1
    have hus : m 1 u s := (hs u).mpr ⟨hu, huTarget⟩
    exact (ht a).mpr ⟨u, hpa, hus⟩

/-- Clause 1 of the topology axioms for the exact grade-two topology label. -/
theorem element_topology_typed (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    ∀ p, m 2 p E.topology → ∃ o t,
      Pair1 m o t p ∧ Ob m E.graph.fields o ∧
      SieveOn m E.graph.fields o t := by
  intro p hp
  obtain ⟨o, t, hpo, hcov⟩ := (E.topology_exact p).mp hp
  obtain ⟨c, x, s, hpobj, hx, hcover, ht⟩ := hcov
  have hob : Ob m E.graph.fields o :=
    (E.graph.objects_exact o).mpr ⟨c, x, hpobj, hx⟩
  have hst : SieveOn m S.cat c s := (cover_typed S.topology_laws hcover).2
  exact ⟨o, t, hpo, hob, lifted_sieve_is_sieve S F E.graph hpobj hx hst ht⟩

/-- Clause 2 of the topology axioms: every maximal sieve covers. -/
theorem element_topology_maximal (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    ∀ o, Ob m E.graph.fields o →
      ∃ t, MaximalSieve m E.graph.fields o t ∧
        Covers m E.topology o t := by
  intro o ho
  obtain ⟨c, x, hpo, hx⟩ := (E.graph.objects_exact o).mp ho
  obtain ⟨s, hmax, hcover⟩ :=
    S.topology_laws.maximal c (F.valid.law.typedFib c x hx)
  obtain ⟨t, _, ht⟩ := lifted_sieve_exists S F E.graph hx
    (cover_typed S.topology_laws hcover).2
  have hcoverE : Covers m E.topology o t :=
    (element_topology_label_read S F E.topology_exact o t).mpr
      ⟨c, x, s, hpo, hx, hcover, ht⟩
  exact ⟨t, lifted_sieve_is_maximal S F E.graph hpo hx hmax ht,
    hcoverE⟩

/-- Precisely the two remaining clauses, with no covert assumption
that they follow from the existing first two. -/
structure ElementTopologyRemaining (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) : Prop where
  pullback : ∀ c d u s,
    Hom m E.graph.fields c d u → Covers m E.topology d s →
      ∃ t, PullbackSieve m E.graph.fields u s t ∧ Covers m E.topology c t
  local_character : ∀ c s t, Covers m E.topology c s →
    SieveOn m E.graph.fields c t →
    (∀ d u, Hom m E.graph.fields d c u → m 1 u s →
      ∃ v, PullbackSieve m E.graph.fields u t v ∧
        Covers m E.topology d v) → Covers m E.topology c t

/-- If the two remaining topology laws are supplied, all remaining
site structure is actually assembled, using the newly constructed category
laws, rather than assuming the complete `HUSite` conclusion. -/
def element_site_of_remaining (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) (h : ElementTopologyRemaining S F E) :
    HUSite m :=
  E.asHUSite S F (element_graph_cat_laws S F E.graph)
    { typed := element_topology_typed S F E
      maximal := element_topology_maximal S F E
      pullback := h.pullback
      local_character := h.local_character }

end MLEST.HUInfinity.ChangeOfSite
