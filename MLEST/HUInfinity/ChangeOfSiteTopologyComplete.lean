import MLEST.HUInfinity.ChangeOfSiteTopologyPullback

/-!
# Change of site, Stage 7: local character and the represented HU site

The proof of local character is not restricted to lifted sieves: it first
projects an arbitrary represented sieve on `(c,x)` to a base sieve and
uses the Stage 6 exact reflection theorem.  For each arrow in a base cover,
we pull back the base sieve and lift it to the element site. The pullback
transport lemma in the previous module and uniqueness of represented
pullbacks force the given covering element-sieve to agree with this lift.
Injectivity of the lift then gives a base covering pullback; the original
Grothendieck local-character axiom finishes the proof.

This is a Lean-source PROOF CANDIDATE, not an independently compiled result.
There are no new axioms or admitted goals in this module.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- Transport of local character from the base site to the actual
represented category of elements, with arbitrary represented sieves. -/
theorem element_topology_local_character (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    ∀ o t r, Covers m E.topology o t →
      SieveOn m E.graph.fields o r →
      (∀ od a, Hom m E.graph.fields od o a → m 1 a t →
        ∃ v, PullbackSieve m E.graph.fields a r v ∧
          Covers m E.topology od v) → Covers m E.topology o r := by
  intro o t r htcover hrSieve hlocal
  obtain ⟨c, x, s, hpo, hx, hscover, ht⟩ :=
    (element_topology_label_read S F E.topology_exact o t).mp htcover
  obtain ⟨q, _, hqSieve, hr⟩ :=
    every_element_sieve_is_lift S F E.graph hpo hx hrSieve
  have hqcover : Covers m S.topology c q := by
    apply S.topology_laws.local_character c s q hscover hqSieve
    intro d u hu hus
    -- Lift the base arrow u with codomain section x to an actual element arrow.
    obtain ⟨y, hact, _⟩ := F.valid.law.total d c u x hu hx
    have hy : (F.code.read m).fib d y :=
      (act_output S.laws F.valid.law hu hact).2
    obtain ⟨a, hpa⟩ := exists_pair S.theory.1.2.1 u x
    obtain ⟨od, hpod⟩ := exists_pair S.theory.1.2.1 d y
    have ha : Hom m E.graph.fields od o a :=
      element_hom_of_pair S F E.graph hpa hpod hpo hu hx hact
    have hat : m 1 a t := (ht a).mpr ⟨u, hpa, hus⟩
    obtain ⟨v, hpullE, hvcover⟩ := hlocal od a ha hat
    -- A covering sieve v over od is, by its exact topology label,
    -- the lift of a covering base sieve q' over d.
    obtain ⟨d', y', q', hpod', hy', hq'cover, hv⟩ :=
      (element_topology_label_read S F E.topology_exact od v).mp hvcover
    obtain ⟨hdEq, hyEq⟩ := pair_coordinates hpod hpod'
    subst d'
    subst y'
    -- Independently pull back q along u in the original site.
    obtain ⟨qpb, _, hpullB, hpullBSieve⟩ :=
      pullback_exists S.theory S.laws S.arrows_hu hu hqSieve
    -- Lift this base pullback to the element site.
    obtain ⟨v0, _, hv0⟩ :=
      lifted_sieve_exists S F E.graph hy hpullBSieve
    have hpullE0 : PullbackSieve m E.graph.fields a r v0 :=
      lifted_sieve_pullback_exact S F E.graph
        hpa hpod hpo hu hx hact hpullB hr hv0
    -- Both v and v0 represent the *same* element-site pullback.
    have hEq : v = v0 :=
      pullback_unique S.theory.1.1.ext1 hpullE hpullE0
    -- Lifting is injective on represented base sieves.
    have hqEq : q' = qpb := lifted_sieves_same_base S hv hv0 hEq
    have hpbCover : Covers m S.topology d qpb := by
      simpa [hqEq] using hq'cover
    exact ⟨qpb, hpullB, hpbCover⟩
  -- Finally: the original arbitrary element sieve r is exactly lift_x(q).
  exact (element_topology_label_read S F E.topology_exact o r).mpr
    ⟨c, x, q, hpo, hx, hqcover, hr⟩

/-- The two remaining represented Grothendieck topology clauses are
obtained from the base site rather than postulated as extra assumptions. -/
theorem element_topology_remaining (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) : ElementTopologyRemaining S F E := by
  exact ⟨element_topology_pullback S F E,
    element_topology_local_character S F E⟩

/-- Full `TopologyOn` witness for the exact grade-two topology label. -/
theorem element_topology_laws (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    TopologyOn m E.graph.fields E.topology := by
  exact {
    typed := element_topology_typed S F E
    maximal := element_topology_maximal S F E
    pullback := element_topology_pullback S F E
    local_character := element_topology_local_character S F E
  }

/-- Fully represented HU category-of-elements site, provided the source
lemmas compile: seven literal HU labels with all `CatLaws` and `TopologyOn`
fields filled by proofs.  The choice selects proved existence of labels,
not an external category or a universe of all presheaves. -/
noncomputable def categoryOfElementsSite (S : HUSite m)
    (F : HUPresheaf S) : HUSite m :=
  (canonicalElementSiteLabels S F).asHUSite S F
    (element_graph_cat_laws S F (canonicalElementSiteLabels S F).graph)
    (element_topology_laws S F (canonicalElementSiteLabels S F))

/-- Existence in the original graded carrier of the represented site for
any given represented HU presheaf. -/
theorem category_of_elements_site_exists (S : HUSite m)
    (F : HUPresheaf S) :
    ∃ E : ElementSiteLabels S F,
      CatLaws m E.graph.fields ∧
      TopologyOn m E.graph.fields E.topology := by
  obtain ⟨E⟩ := element_site_labels_exist S F
  exact ⟨E, element_graph_cat_laws S F E.graph,
    element_topology_laws S F E⟩

end MLEST.HUInfinity.ChangeOfSite
