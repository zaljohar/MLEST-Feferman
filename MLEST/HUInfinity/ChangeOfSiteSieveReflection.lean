import MLEST.HUInfinity.ChangeOfSiteCatLaws

/-!
# Represented sieves on categories of elements: base projection

The nontrivial input to the Grothendieck local-character axiom is not
merely that base covers lift.  It is the converse: every represented sieve
above `(c,x)` must be exactly a lift of some represented base sieve.

This module constructs the projected grade-one sieve using the repository's
fixed-container comprehension and proves its exact correspondence with
the original one.  In particular no comprehension over arbitrary Lean
predicates is used.

Candidate Lean source, not kernel-checked in the current environment.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- The projection of a sieve on `(c,x)` contains precisely those base
arrows `u` whose unique lift with codomain section `x` belongs to `t`. -/
def ProjectedSieveMember (m : Membership A) (x t u : A) : Prop :=
  ∃ a, Pair1 m u x a ∧ m 1 a t

/-- The projection always admits an actual grade-one HU label, obtained
by bounded fixed-container comprehension over the base arrow set. -/
theorem projected_sieve_label_exists (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o t x : A}
    (ht : SieveOn m E.fields o t) :
    ∃ s, HU m s ∧ Rep m 1 s (ProjectedSieveMember m x t) := by
  apply first_represent_arrow_subset (C := S.cat) S.theory S.arrows_hu
    (P := ProjectedSieveMember m x t)
  · fo_fixed
  · intro u hh
    obtain ⟨a, hp, ha⟩ := hh
    have hmem : m 2 a E.fields.arrows := (ht.typed a ha).1
    obtain ⟨v, y, hp', c, hv, _⟩ := (E.arrows_exact a).mp hmem
    obtain ⟨hue, _⟩ := pair_coordinates hp hp'
    subst v
    exact (graph_endpoints S.laws.2.1 hv).1

/-- Any chosen representation of the projected sieve gives the exact
arrow-membership equivalence, not just an injection. -/
theorem projected_sieve_membership (S : HUSite m)
    {x t s u a : A}
    (hs : Rep m 1 s (ProjectedSieveMember m x t))
    (hp : Pair1 m u x a) :
    m 1 u s ↔ m 1 a t := by
  constructor
  · intro hu
    obtain ⟨a', hp', ha'⟩ := (hs u).mp hu
    have he : a = a' := pair_code_unique S.theory.1.1.ext1 hp hp'
    exact he ▸ ha'
  · intro ha
    exact (hs u).mpr ⟨a, hp, ha⟩

/-- An arbitrary represented sieve on `(c,x)` is exactly the lift of
its projected sieve. This is an equality of first-extension predicates
on ALL elements, not an assertion limited to known arrow labels. -/
theorem projected_sieve_lifts_back (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o c x t s : A}
    (hp : Pair1 m c x o) (ht : SieveOn m E.fields o t)
    (hs : Rep m 1 s (ProjectedSieveMember m x t)) :
    Rep m 1 t (LiftedSieveMember m s x) := by
  intro a
  constructor
  · intro ha
    obtain ⟨d, hom⟩ := (ht.typed a ha).2
    obtain ⟨_, _, u, y, c', hpa, hpo, _⟩ :=
      (element_target_read S F E a o).mp hom.2
    obtain ⟨hc, hy⟩ := pair_coordinates hp hpo
    subst c'
    subst y
    have hsu : m 1 u s := (hs u).mpr ⟨a, hpa, ha⟩
    exact ⟨u, hpa, hsu⟩
  · rintro ⟨u, hpa, hu⟩
    exact (projected_sieve_membership S hs hpa).mp hu

/-- The projected label is a genuine sieve on the original represented
category, including downward closure under all base arrows. -/
theorem projected_sieve_is_sieve (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o c x t s : A}
    (hp : Pair1 m c x o)
    (hx : (F.code.read m).fib c x)
    (ht : SieveOn m E.fields o t)
    (hs : Rep m 1 s (ProjectedSieveMember m x t)) :
    SieveOn m S.cat c s := by
  constructor
  · intro u hu
    obtain ⟨a, hpa, ha⟩ := (hs u).mp hu
    obtain ⟨od, hhom⟩ := (ht.typed a ha).2
    obtain ⟨_, _, u', y, c', hpa', hpo', htarget⟩ :=
      (element_target_read S F E a o).mp hhom.2
    obtain ⟨hu', _⟩ := pair_coordinates hpa hpa'
    subst u'
    obtain ⟨hc', _⟩ := pair_coordinates hp hpo'
    subst c'
    have hbase : m 2 u S.cat.arrows :=
      (graph_endpoints S.laws.2.1 htarget).1
    obtain ⟨d, hd, _⟩ := S.laws.1.2 u hbase
    exact ⟨hbase, d, hd.2, htarget⟩
  · intro d e u v w hu hv hw hus
    obtain ⟨a, hpa, ham⟩ := (hs u).mp hus
    obtain ⟨y, hact, _⟩ := F.valid.law.total d c u x hu hx
    have hy : (F.code.read m).fib d y :=
      (act_output S.laws F.valid.law hu hact).2
    obtain ⟨od, hpod⟩ := exists_pair S.theory.1.2.1 d y
    -- Only the codomain of b matters: the actual source of b may be
    -- a different section, and is supplied by its own restriction.
    obtain ⟨z, hrestr, _⟩ := F.valid.law.total e d v y hv hy
    obtain ⟨oe', hpoe'⟩ := exists_pair S.theory.1.2.1 e z
    obtain ⟨b, hpb⟩ := exists_pair S.theory.1.2.1 v y
    obtain ⟨h, hph⟩ := exists_pair S.theory.1.2.1 w x
    have ht_a : Graph2 m E.fields.target a o :=
      (element_target_pair_iff S F E hpa hu.2 hx o).mpr hp
    have hs_a : Graph2 m E.fields.source a od :=
      (element_source_pair_iff S F E hpa hu hx od).mpr ⟨y, hpod, hact⟩
    have ht_b : Graph2 m E.fields.target b od :=
      (element_target_pair_iff S F E hpb hv.2 hy od).mpr hpod
    have hs_b : Graph2 m E.fields.source b oe' :=
      (element_source_pair_iff S F E hpb hv hy oe').mpr
        ⟨z, hpoe', hrestr⟩
    have hab : Graph3 m E.fields.comp a b h :=
      element_comp_intro S F E hpa hpb hph hv hu hw hact
    have hmt : m 1 h t :=
      ht.downward od oe' a b h ⟨hs_a, ht_a⟩
        ⟨hs_b, ht_b⟩ hab ham
    exact (hs w).mpr ⟨h, hph, hmt⟩

/-- Existence of a base sieve whose lift is exactly the original
represented element sieve. This is the projection-lifting equivalence
needed for local character. -/
theorem every_element_sieve_is_lift (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o c x t : A}
    (hp : Pair1 m c x o) (hx : (F.code.read m).fib c x)
    (ht : SieveOn m E.fields o t) :
    ∃ s, HU m s ∧ SieveOn m S.cat c s ∧
      Rep m 1 t (LiftedSieveMember m s x) := by
  obtain ⟨s, hsHU, hs⟩ := projected_sieve_label_exists S F E ht
  exact ⟨s, hsHU, projected_sieve_is_sieve S F E hp hx ht hs,
    projected_sieve_lifts_back S F E hp ht hs⟩

end MLEST.HUInfinity.ChangeOfSite
