import MLEST.HUInfinity.ChangeOfSiteTopologyCore

/-!
# Change of site, Stage 7: represented pullback of lifted sieves

This file bridges a base sieve pullback with the *literal* first-membership
sieve labels on the represented category of elements.  The key theorem
`lifted_sieve_pullback_exact` proves equality of the defining predicates for
all arrow labels, without assuming a pre-existing site topology.

No new axioms or `sorry` are introduced.  IMPORTANT: this is an uncompiled
Lean proof candidate, not a kernel certificate.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- Unpack a represented element-arrow hom into its uniquely determined base
arrow, its target section, and the restriction to its source section. -/
theorem element_hom_to_base (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {od oc a : A}
    (ha : Hom m E.fields od oc a) :
    ∃ d c u x y,
      Pair1 m u x a ∧ Pair1 m d y od ∧ Pair1 m c x oc ∧
      Hom m S.cat d c u ∧ (F.code.read m).act u x y := by
  obtain ⟨_, _, u, x, d, y, hpa, hpod, hsu, hact⟩ :=
    (element_source_read S F E a od).mp ha.1
  obtain ⟨_, _, u', x', c, hpa', hpoc, htu⟩ :=
    (element_target_read S F E a oc).mp ha.2
  obtain ⟨huEq, hxEq⟩ := pair_coordinates hpa hpa'
  subst u'
  subst x'
  exact ⟨d, c, u, x, y, hpa, hpod, hpoc, ⟨hsu, htu⟩, hact⟩

/-- Conversely, an arrow of the base together with a section and its
restriction is a hom in the represented category of elements. -/
theorem element_hom_of_pair (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F)
    {od oc a d c u x y : A}
    (hpa : Pair1 m u x a) (hpod : Pair1 m d y od)
    (hpoc : Pair1 m c x oc) (hu : Hom m S.cat d c u)
    (hx : (F.code.read m).fib c x)
    (hact : (F.code.read m).act u x y) :
    Hom m E.fields od oc a := by
  exact ⟨
    (element_source_pair_iff S F E hpa hu hx od).mpr ⟨y, hpod, hact⟩,
    (element_target_pair_iff S F E hpa hu.2 hx oc).mpr hpoc⟩

/-- Equality of lifted first extensions reflects equality of the BASE
sieves.  It is crucial here that `Pair1` gives an actual code for *every*
pair `(u,x)`, even if `u` is not an arrow in the sieve. -/
theorem lifted_sieves_same_base (S : HUSite m) {x s r t v : A}
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hv : Rep m 1 v (LiftedSieveMember m r x))
    (h : t = v) : s = r := by
  apply S.theory.1.1.ext1
  intro u
  obtain ⟨a, hpa⟩ := exists_pair S.theory.1.2.1 u x
  constructor
  · intro hus
    have hat : m 1 a t := (lifted_sieve_mem_iff ht hpa).mpr hus
    have hav : m 1 a v := h ▸ hat
    exact (lifted_sieve_mem_iff hv hpa).mp hav
  · intro hur
    have hav : m 1 a v := (lifted_sieve_mem_iff hv hpa).mpr hur
    have hat : m 1 a t := h.symm ▸ hav
    exact (lifted_sieve_mem_iff ht hpa).mp hat

/-- The exact base-change equation at membership one:

    (u,x)^* (lift_x(s))  =  lift_y(u^*s)

where `F(u)(x)=y`.  All sets here are actual represented labels; no
unrestricted comprehension or choice of external sieves is used.
-/
theorem lifted_sieve_pullback_exact (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F)
    {a od oc u x y d c s r t v : A}
    (hpa : Pair1 m u x a)
    (hpod : Pair1 m d y od) (hpoc : Pair1 m c x oc)
    (hu : Hom m S.cat d c u) (hx : (F.code.read m).fib c x)
    (hact : (F.code.read m).act u x y)
    (hr : PullbackSieve m S.cat u s r)
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hv : Rep m 1 v (LiftedSieveMember m r y)) :
    PullbackSieve m E.fields a t v := by
  have ha : Hom m E.fields od oc a :=
    element_hom_of_pair S F E hpa hpod hpoc hu hx hact
  have hy : (F.code.read m).fib d y :=
    (act_output S.laws F.valid.law hu hact).2
  intro b
  constructor
  · intro hb
    obtain ⟨q, hpb, hqr⟩ := (hv b).mp hb
    obtain ⟨e, w, hqHom, hco, hwS⟩ :=
      (pullback_mem_iff S.laws hu hr q).mp hqr
    obtain ⟨z, hz, _⟩ := F.valid.law.total e d q y hqHom hy
    obtain ⟨oe, hpoe⟩ := exists_pair S.theory.1.2.1 e z
    have hbHom : Hom m E.fields oe od b :=
      element_hom_of_pair S F E hpb hpoe hpod hqHom hy hz
    obtain ⟨h, hph⟩ := exists_pair S.theory.1.2.1 w x
    have hcomp : Co m E.fields a b h :=
      element_comp_intro S F E hpa hpb hph hqHom hu hco hact
    have hhs : m 1 h t := (ht h).mpr ⟨w, hph, hwS⟩
    exact ⟨oe, od, oc, h, hbHom, ha, hcomp, hhs⟩
  · rintro ⟨oe, od', oc', h, hbHom, ha', hcomp, hht⟩
    obtain ⟨w, hph, hws⟩ := (ht h).mp hht
    obtain ⟨_, _, _, u', x', q, z, w',
      hpa', hpb', hph', hco, _⟩ :=
      (element_comp_read S F E a b h).mp hcomp
    obtain ⟨huEq, hxEq⟩ := pair_coordinates hpa hpa'
    subst u'
    subst x'
    obtain ⟨hwEq, _⟩ := pair_coordinates hph hph'
    subst w'
    have hends := hom_ends (element_graph_cat_laws S F E) ha' ha
    have hod : od' = od := hends.1
    subst od'
    obtain ⟨e, d', q', z', y', hpb'', _, hpod', hqBase, _⟩ :=
      element_hom_to_base S F E hbHom
    obtain ⟨hdEq, hyEq⟩ := pair_coordinates hpod hpod'
    obtain ⟨hqEq, hzEq⟩ := pair_coordinates hpb' hpb''
    have hqBase' : Hom m S.cat e d q := by
      simpa [hdEq, hqEq] using hqBase
    have hpbY : Pair1 m q y b := by
      have hzy : z = y := hzEq.trans hyEq.symm
      simpa [hzy] using hpb'
    have hqr : m 1 q r :=
      (pullback_mem_iff S.laws hu hr q).mpr
        ⟨e, w, hqBase', hco, hws⟩
    exact (hv b).mpr ⟨q, hpbY, hqr⟩

/-- Topology pullback stability: all represented element covers pull back
to represented element covers, and the pullback sieve is an actual label. -/
theorem element_topology_pullback (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    ∀ od oc a t, Hom m E.graph.fields od oc a →
      Covers m E.topology oc t →
      ∃ v, PullbackSieve m E.graph.fields a t v ∧
        Covers m E.topology od v := by
  intro od oc a t ha hcover
  obtain ⟨c, x, s, hpoc, hx, hc, ht⟩ :=
    (element_topology_label_read S F E.topology_exact oc t).mp hcover
  obtain ⟨d, c', u, x', y, hpa, hpod, hpoc', hu, hact⟩ :=
    element_hom_to_base S F E.graph ha
  obtain ⟨hcEq, hxEq⟩ := pair_coordinates hpoc hpoc'
  subst c'
  subst x'
  obtain ⟨r, hr, hcoverR⟩ := S.topology_laws.pullback d c u s hu hc
  have hy : (F.code.read m).fib d y :=
    (act_output S.laws F.valid.law hu hact).2
  obtain ⟨v, _, hv⟩ :=
    lifted_sieve_exists S F E.graph hy
      (cover_typed S.topology_laws hcoverR).2
  have hcoverE : Covers m E.topology od v :=
    (element_topology_label_read S F E.topology_exact od v).mpr
      ⟨d, y, r, hpod, hy, hcoverR, hv⟩
  exact ⟨v, lifted_sieve_pullback_exact S F E.graph
    hpa hpod hpoc hu hx hact hr ht hv, hcoverE⟩

end MLEST.HUInfinity.ChangeOfSite
