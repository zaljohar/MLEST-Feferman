import MLEST.HUInfinity.ChangeOfSiteSliceLabels

/-!
# Stage 9: functional graph and projection lemmas for the slice construction

Unlike Stage 8's existence of HU graph labels, these statements use the
already-defined fiber/action/projection relations and establish functional
properties. They supply **part** of `PshLaw` and `NatLaw`, not a bundled
presheaf, a `NaturalCode`, or a slice equivalence.

The source is a Lean proof candidate. No kernel compilation is claimed.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- A grade-two total-family action is single-valued. The pair tags are
indispensable: even when two fibers have a common payload, their pairs
remain distinguishable. -/
theorem slice_total_action_functional
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {u z z₁ z₂ : A}
    (h₁ : SliceTotalActionRel S F G u z z₁)
    (h₂ : SliceTotalActionRel S F G u z z₂) : z₁ = z₂ := by
  obtain ⟨x₁, y₁, x₁', y₁', a₁, hz₁, hout₁, ha₁, hF₁, hG₁⟩ := h₁
  obtain ⟨x₂, y₂, x₂', y₂', a₂, hz₂, hout₂, ha₂, hF₂, hG₂⟩ := h₂
  have hx : x₁ = x₂ := (pair_coordinates hz₁ hz₂).1
  have hy : y₁ = y₂ := (pair_coordinates hz₁ hz₂).2
  subst x₂
  subst y₂
  have ha : a₁ = a₂ := pair_code_unique S.theory.1.1.ext1 ha₁ ha₂
  subst a₂
  have hx' : x₁' = x₂' := act_unique F.valid.law hF₁ hF₂
  have hy' : y₁' = y₂' := act_unique G.valid.law hG₁ hG₂
  subst x₂'
  subst y₂'
  exact pair_code_unique S.theory.1.1.ext1 hout₁ hout₂

/-- A fiber action is single-valued, because its graph is a restriction
of the original represented action on H. -/
theorem slice_fiber_action_functional
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {a y y₁ y₂ : A}
    (h₁ : SliceFiberActionRel S η a y y₁)
    (h₂ : SliceFiberActionRel S η a y y₂) : y₁ = y₂ := by
  obtain ⟨u₁, x₁, c₁, ha₁, ht₁, hη₁, hH₁⟩ := h₁
  obtain ⟨u₂, x₂, c₂, ha₂, ht₂, hη₂, hH₂⟩ := h₂
  have hu : u₁ = u₂ := (pair_coordinates ha₁ ha₂).1
  subst u₂
  exact act_unique H.valid.law hH₁ hH₂

/-- When a tagged section is restricted, the first coordinate is
restricted by F. This is the graph-level naturality equation of the
projection; it does NOT depend on a choice of totalization label. -/
theorem slice_total_action_projects
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {u z z' c x : A}
    (hact : SliceTotalActionRel S F G u z z')
    (hproj : SliceTotalProjectionRel S F G c z x) :
    ∃ x' y', (F.code.read m).act u x x' ∧ Pair1 m x' y' z' := by
  obtain ⟨x₀, y₀, x₁, y₁, a, hpz, hpz', hpa, hF, hG⟩ := hact
  obtain ⟨_, y, hp⟩ := hproj
  have hx : x₀ = x := (pair_coordinates hpz hp).1
  subst x₀
  exact ⟨x₁, y₁, hF, hpz'⟩

/-- The fiber-action target belongs to the fiber over the element whose
primitive ordered-pair code is `(c,x)`. Here `c` is the codomain of the
original base arrow. -/
theorem slice_fiber_action_input_typed
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {a y y' o c x : A}
    (hact : SliceFiberActionRel S η a y y')
    (ho : Pair1 m c x o)
    (ha : ∃ u, Pair1 m u x a ∧ Graph2 m S.cat.target u c) :
    SliceFiberRel S η o y := by
  obtain ⟨u₀, x₀, c₀, hp₀, ht₀, hη₀, hH₀⟩ := hact
  obtain ⟨u, hpa, ht⟩ := ha
  have hu : u₀ = u := (pair_coordinates hp₀ hpa).1
  have hx : x₀ = x := (pair_coordinates hp₀ hpa).2
  subst u₀
  subst x₀
  have hc : c₀ = c := graph_functional S.laws.2.1 ht₀ ht
  subst c₀
  exact ⟨c, x, ho, (η.property.law.typed c y x hη₀).1, hη₀⟩

/-- The fiber relation has disjoint indexing: an element code `o`
uniquely determines the base object and base section x (given the
unambiguous primitive pair code). -/
theorem slice_fiber_index_unique
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {o y c₁ c₂ x₁ x₂ : A}
    (h₁ : Pair1 m c₁ x₁ o) (h₂ : Pair1 m c₂ x₂ o) :
    c₁ = c₂ ∧ x₁ = x₂ :=
  pair_coordinates h₁ h₂

/-- The output of the fiber relation is a genuine section of the domain
H, and its associated base tag is in F. -/
theorem slice_fiber_base_and_domain_typed
    (S : HUSite m) {F H : HUPresheaf S} (η : H ⟶ F)
    {o y c x : A}
    (h : SliceFiberRel S η o y) (hp : Pair1 m c x o) :
    (H.code.read m).fib c y ∧ (F.code.read m).fib c x := by
  obtain ⟨d, z, hd, hy, hη⟩ := h
  have hindices := pair_coordinates hd hp
  rcases hindices with ⟨rfl, rfl⟩
  exact η.property.law.typed d y z hη

end MLEST.HUInfinity.ChangeOfSite

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- For every base arrow `u : c ⟶ d` and tagged section over d, the
new total-family action has an output over c. The arrow `(u,x)` in the
category of elements is explicitly constructed from the F-restriction;
its existence is *not* postulated by a choice of arbitrary external maps. -/
theorem slice_total_action_total_witness
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c d u z : A} (hu : Hom m S.cat c d u)
    (hz : SliceTotalFiberRel S F G d z) :
    ∃ z', SliceTotalFiberRel S F G c z' ∧
      SliceTotalActionRel S F G u z z' := by
  obtain ⟨x, y, o, hzpair, hopair, hFx, hGy⟩ := hz
  obtain ⟨x', hFxAct, _⟩ := F.valid.law.total c d u x hu hFx
  have hFx' : (F.code.read m).fib c x' :=
    (act_output S.laws F.valid.law hu hFxAct).2
  obtain ⟨a, hapair⟩ := exists_pair S.theory.1.2.1 u x
  obtain ⟨o', hopair'⟩ := exists_pair S.theory.1.2.1 c x'
  have he : Hom m (categoryOfElementsSite S F).cat o' o a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields o' o a
    exact element_hom_of_pair S F (canonicalElementSiteLabels S F).graph
      hapair hopair' hopair hu hFx hFxAct
  obtain ⟨y', hGyAct, _⟩ := G.valid.law.total o' o a y he hGy
  have hGy' : (G.code.read m).fib o' y' :=
    (act_output (categoryOfElementsSite S F).laws G.valid.law he hGyAct).2
  obtain ⟨z', hzpair'⟩ := exists_pair S.theory.1.2.1 x' y'
  refine ⟨z', ⟨x', y', o', hzpair', hopair', hFx', hGy'⟩, ?_⟩
  exact ⟨x, y, x', y', a, hzpair, hzpair', hapair, hFxAct, hGyAct⟩

/-- The total-family action meets the entire functionality/totality clause
of the base `PshLaw`, assuming the Stage 7 represented element site. -/
theorem slice_total_action_total
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c d u z : A} (hu : Hom m S.cat c d u)
    (hz : SliceTotalFiberRel S F G d z) :
    ∃! z', SliceTotalActionRel S F G u z z' := by
  obtain ⟨z', _, hact⟩ := slice_total_action_total_witness S F G hu hz
  exact ⟨z', hact, fun z'' hz'' =>
    slice_total_action_functional S F G hz'' hact⟩

end MLEST.HUInfinity.ChangeOfSite

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- The tagged total-fiber relation has the correct base-object typing. -/
theorem slice_total_fiber_typed
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c z : A} (hz : SliceTotalFiberRel S F G c z) : Ob m S.cat c := by
  obtain ⟨x, y, o, hpz, hpo, hx, hy⟩ := hz
  exact F.valid.law.typedFib c x hx

/-- Typed actions upstairs have the same base arrow and tagged domain and
codomain fibers downstairs. This establishes the `typedAct` part of the
candidate total presheaf's `PshLaw`.

The essential point is that an element arrow `(u,x)` determines both its
base endpoints and its restricted source section: there are no free,
independently chosen source tags. -/
theorem slice_total_action_typed
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {u z z' : A} (hact : SliceTotalActionRel S F G u z z') :
    ∃ c d, Hom m S.cat c d u ∧
      SliceTotalFiberRel S F G d z ∧
      SliceTotalFiberRel S F G c z' := by
  obtain ⟨x, y, x', y', a, hpz, hpz', hpa, hF, hG⟩ := hact
  obtain ⟨c, d, hu, hFx, hFx'⟩ := F.valid.law.typedAct u x x' hF
  obtain ⟨od, oc, he, hGy, hGy'⟩ := G.valid.law.typedAct a y y' hG
  have he' : Hom m (canonicalElementSiteLabels S F).graph.fields od oc a := by
    change Hom m (canonicalElementSiteLabels S F).graph.fields od oc a at he
    exact he
  obtain ⟨d₀, c₀, u₀, x₀, v₀, hpa₀, hpod, hpoc, hu₀, hAct₀⟩ :=
    element_hom_to_base S F (canonicalElementSiteLabels S F).graph he'
  have hueq : u₀ = u := (pair_coordinates hpa₀ hpa).1
  have hxeq : x₀ = x := (pair_coordinates hpa₀ hpa).2
  subst u₀
  subst x₀
  have hdeq : d₀ = c := graph_functional S.laws.1 hu₀.1 hu.1
  have hceq : c₀ = d := graph_functional S.laws.2.1 hu₀.2 hu.2
  have hveq : v₀ = x' := act_unique F.valid.law hAct₀ hF
  subst d₀
  subst c₀
  subst v₀
  exact ⟨c, d, hu,
    ⟨x, y, oc, hpz, hpoc, hFx, hGy⟩,
    ⟨x', y', od, hpz', hpod, hFx', hGy'⟩⟩

end MLEST.HUInfinity.ChangeOfSite

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- Identity restrictions on tagged total fibers are represented by the
same tagged section. This is the `PshLaw.ident` candidate for Σ_F G. -/
theorem slice_total_action_ident
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {c i z : A} (hi : Id m S.cat c i)
    (hz : SliceTotalFiberRel S F G c z) :
    SliceTotalActionRel S F G i z z := by
  obtain ⟨x, y, o, hpz, hpo, hFx, hGy⟩ := hz
  let E := canonicalElementSiteLabels S F
  obtain ⟨a, hpa⟩ := exists_pair S.theory.1.2.1 i x
  have hbase : Hom m S.cat c c i := ident_hom S.laws hi
  have hobj : m 2 o E.graph.fields.objects :=
    (E.graph.objects_exact o).mpr ⟨c, x, hpo, hFx⟩
  have har : m 2 a E.graph.fields.arrows :=
    (E.graph.arrows_exact a).mpr ⟨i, x, hpa, c, hbase.2, hFx⟩
  have hiE : Id m (categoryOfElementsSite S F).cat o a := by
    change Graph2 m E.graph.fields.ident o a
    exact (element_ident_read S F E.graph o a).mpr
      ⟨hobj, har, c, x, i, hpo, hpa, hi⟩
  have hG : (G.code.read m).act a y y :=
    G.valid.law.ident o a y hiE hGy
  exact ⟨x, y, x, y, a, hpz, hpz, hpa,
    F.valid.law.ident c i x hi hFx, hG⟩

end MLEST.HUInfinity.ChangeOfSite

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- Composition of total-family restrictions, using the *represented*
category-of-elements composition `(g,x) ∘ (f,F(g)x)=(g∘f,x)`.
This supplies the fifth `PshLaw` proof candidate for the total family. -/
theorem slice_total_action_comp
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F))
    {g f h z₀ z₁ z₂ : A}
    (hco : Co m S.cat g f h)
    (hg : SliceTotalActionRel S F G g z₀ z₁)
    (hf : SliceTotalActionRel S F G f z₁ z₂) :
    SliceTotalActionRel S F G h z₀ z₂ := by
  obtain ⟨x₀, y₀, x₁, y₁, ga, hpz₀, hpz₁, hpga, hFg, hGg⟩ := hg
  obtain ⟨x₁', y₁', x₂, y₂, fa, hpz₁', hpz₂, hpfa, hFf, hGf⟩ := hf
  have hx₁ : x₁ = x₁' := (pair_coordinates hpz₁ hpz₁').1
  have hy₁ : y₁ = y₁' := (pair_coordinates hpz₁ hpz₁').2
  subst x₁'
  subst y₁'
  obtain ⟨d, c, hgbase, _, _⟩ := F.valid.law.typedAct g x₀ x₁ hFg
  obtain ⟨a, b, hfbase, _, _⟩ := F.valid.law.typedAct f x₁ x₂ hFf
  obtain ⟨_, _, mid, hft, hgs⟩ := (co_exact S.laws hco).1
  have hb : b = mid := graph_functional S.laws.2.1 hfbase.2 hft
  have hd : d = mid := graph_functional S.laws.1 hgbase.1 hgs
  subst b
  subst d
  obtain ⟨ka, hpka⟩ := exists_pair S.theory.1.2.1 h x₀
  let E := canonicalElementSiteLabels S F
  have hcoe : Co m (categoryOfElementsSite S F).cat ga fa ka := by
    change Graph3 m E.graph.fields.comp ga fa ka
    exact element_comp_intro S F E.graph hpga hpfa hpka
      hfbase hgbase hco hFg
  have hFcomp : (F.code.read m).act h x₀ x₂ :=
    F.valid.law.comp g f h x₀ x₁ x₂ hco hFg hFf
  have hGcomp : (G.code.read m).act ka y₀ y₂ :=
    G.valid.law.comp ga fa ka y₀ y₁ y₂ hcoe hGg hGf
  exact ⟨x₀, y₀, x₂, y₂, ka, hpz₀, hpz₂, hpka, hFcomp, hGcomp⟩

/-- The complete five-field presheaf-law record for the tagged total
family, **conditional on compilation** of the preceding proof scripts. -/
theorem slice_total_presheaf_law
    (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    PshLaw m S.cat
      ⟨SliceTotalFiberRel S F G, SliceTotalActionRel S F G⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c z hz
    exact slice_total_fiber_typed S F G hz
  · intro u z z' hact
    exact slice_total_action_typed S F G hact
  · intro c d u z hu hz
    exact slice_total_action_total S F G hu hz
  · intro c i z hi hz
    exact slice_total_action_ident S F G hi hz
  · intro g f h z₀ z₁ z₂ hco hg hf
    exact slice_total_action_comp S F G hco hg hf

end MLEST.HUInfinity.ChangeOfSite
