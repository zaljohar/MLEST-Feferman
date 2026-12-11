import MLEST.HUInfinity.SheafCategories
import MLEST.HUInfinity.SheafMatching
import MLEST.HUInfinity.SheafSites

/-!
# Category of elements: grade-two graph labels

This is the first INTERNAL part of the change-of-site programme.  Unlike the
external `ChangeOfSiteElements` layer, every code produced here is a literal
member of the original carrier `A`, constructed by the existing fixed-container
comprehension scheme.  The six fields are not claimed to satisfy `CatLaws`
until their readout, functional/total properties and the category equations
have been proved.  In particular this file does not construct an `HUSite`.

Representation convention:
  objects are Kuratowski pairs `(c,x)` with `x ∈ F(c)`;
  arrows are pairs `(u,x)` with `u : d ⟶ c` and `x ∈ F(c)`.
The latter compact encoding determines the source section by restriction.

No new axioms or `sorry` are used.  This is a source-level draft; a Lean
kernel compilation is NOT claimed here.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- The pair `(c,x)` is an object of the represented category of elements
exactly when `x` belongs to the represented fiber over `c`. -/
def ElementObjectRel (S : HUSite m) (F : HUPresheaf S) (c x : A) : Prop :=
  (F.code.read m).fib c x

/-- An arrow is encoded minimally as `(u,x)`, with `x` in the fiber of the
codomain of `u`.  Its source value will be the restriction of `x` along `u`. -/
def ElementArrowRel (S : HUSite m) (F : HUPresheaf S) (u x : A) : Prop :=
  ∃ c, Graph2 m S.cat.target u c ∧ ElementObjectRel S F c x

/-- For the category-of-elements object and arrow labels `o` and `a`, the
source of `(u,x)` is `(c,y)` where `c = source(u)` and `F(u)(x)=y`. -/
def ElementSourceRel (S : HUSite m) (F : HUPresheaf S)
    (o a : A) (arrow obj : A) : Prop :=
  m 2 arrow a ∧ m 2 obj o ∧
    ∃ u x c y, Pair1 m u x arrow ∧ Pair1 m c y obj ∧
      Graph2 m S.cat.source u c ∧ (F.code.read m).act u x y

/-- The target of `(u,x)` is `(target(u),x)`. -/
def ElementTargetRel (S : HUSite m) (F : HUPresheaf S)
    (o a : A) (arrow obj : A) : Prop :=
  m 2 arrow a ∧ m 2 obj o ∧
    ∃ u x c, Pair1 m u x arrow ∧ Pair1 m c x obj ∧
      Graph2 m S.cat.target u c

/-- The identity of `(c,x)` is `(id_c,x)`. -/
def ElementIdentRel (S : HUSite m) (F : HUPresheaf S)
    (o a : A) (obj arrow : A) : Prop :=
  m 2 obj o ∧ m 2 arrow a ∧
    ∃ c x i, Pair1 m c x obj ∧ Pair1 m i x arrow ∧
      Graph2 m S.cat.ident c i

/-- Composition: if `f=(u,x)` and `g=(v,y)` with `F(v)(y)=x`,
then `g ∘ f = (v ∘ u,y)`.  The ordering matches `Co m C g f h`. -/
def ElementCompRel (S : HUSite m) (F : HUPresheaf S)
    (a : A) (g f h : A) : Prop :=
  m 2 g a ∧ m 2 f a ∧ m 2 h a ∧
    ∃ v y u x w, Pair1 m v y g ∧ Pair1 m u x f ∧
      Pair1 m w y h ∧ Co m S.cat v u w ∧
      (F.code.read m).act v y x

/-- All six `CatFields` labels, with exact membership-two readouts and
hereditary uniformity witnesses.  This is deliberately NOT `CatLaws`. -/
structure ElementGraphCodes (S : HUSite m) (F : HUPresheaf S) where
  fields : CatFields A
  objects_hu : HU m fields.objects
  arrows_hu : HU m fields.arrows
  source_hu : HU m fields.source
  target_hu : HU m fields.target
  ident_hu : HU m fields.ident
  comp_hu : HU m fields.comp
  objects_exact : ExactBin m 2 fields.objects (ElementObjectRel S F)
  arrows_exact : ExactBin m 2 fields.arrows (ElementArrowRel S F)
  source_exact : ExactBin m 2 fields.source
    (ElementSourceRel S F fields.objects fields.arrows)
  target_exact : ExactBin m 2 fields.target
    (ElementTargetRel S F fields.objects fields.arrows)
  ident_exact : ExactBin m 2 fields.ident
    (ElementIdentRel S F fields.objects fields.arrows)
  comp_exact : ExactTer m 2 fields.comp
    (ElementCompRel S F fields.arrows)

/-- Actual grade-two set of element OBJECTS, not an external sigma type.
Its existence uses only fixed-container comprehension and HU closure. -/
theorem element_objects_exist (S : HUSite m) (F : HUPresheaf S) :
    ∃ o, HU m o ∧ ExactBin m 2 o (ElementObjectRel S F) := by
  -- The existing presheaf fiber graph IS already the object set.
  exact ⟨F.code.fibers, F.valid.fibers_hu, F.valid.fibers_exact⟩

/-- Actual grade-two set of element ARROWS, encoded as `(u,x)` with no
artificial third coordinate.  Both coordinates are hereditary uniform. -/
theorem element_arrows_exist (S : HUSite m) (F : HUPresheaf S) :
    ∃ a, HU m a ∧ ExactBin m 2 a (ElementArrowRel S F) := by
  have L := S.theory.1.1.levels 2 le_rfl
  have h : ∃ a, ExactBin m 2 a (ElementArrowRel S F) := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    dsimp [ElementArrowRel, ElementObjectRel]
    fo_fixed
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_, ha⟩
  apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 ha
  intro u x hx
  obtain ⟨c, ht, hfx⟩ := hx
  exact ⟨hu_member2 S.arrows_hu (graph_endpoints S.laws.2.1 ht).1,
    presheaf_value_hu F.valid hfx⟩

/-- The first genuinely internal existence result: all six category-field
labels are present at grade two, and all six are HU.  Their `CatLaws`
remain a separate mathematical/Lean obligation. -/
theorem element_graph_codes_exist (S : HUSite m) (F : HUPresheaf S) :
    Nonempty (ElementGraphCodes S F) := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨o, hoHU, ho⟩ := element_objects_exist S F
  obtain ⟨a, haHU, ha⟩ := element_arrows_exist S F
  have hsrc : ∃ s, ExactBin m 2 s (ElementSourceRel S F o a) := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    dsimp [ElementSourceRel]
    fo_fixed
  have htgt : ∃ t, ExactBin m 2 t (ElementTargetRel S F o a) := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    dsimp [ElementTargetRel]
    fo_fixed
  have hid : ∃ i, ExactBin m 2 i (ElementIdentRel S F o a) := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    dsimp [ElementIdentRel]
    fo_fixed
  have hcomp : ∃ k, ExactTer m 2 k (ElementCompRel S F a) := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    dsimp [ElementCompRel]
    fo_fixed
  obtain ⟨s, hs⟩ := hsrc
  obtain ⟨t, ht⟩ := htgt
  obtain ⟨i, hi⟩ := hid
  obtain ⟨k, hk⟩ := hcomp
  have hsHU : HU m s := by
    apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 hs
    intro arrow obj hh
    exact ⟨hu_member2 haHU hh.1, hu_member2 hoHU hh.2.1⟩
  have htHU : HU m t := by
    apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 ht
    intro arrow obj hh
    exact ⟨hu_member2 haHU hh.1, hu_member2 hoHU hh.2.1⟩
  have hiHU : HU m i := by
    apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 hi
    intro obj arrow hh
    exact ⟨hu_member2 hoHU hh.1, hu_member2 haHU hh.2.1⟩
  have hkHU : HU m k := by
    apply hu_exact_ter L.comp L.uc S.theory.1.1.ext1 hk
    intro g f h hh
    exact ⟨hu_member2 haHU hh.1, hu_member2 haHU hh.2.1,
      hu_member2 haHU hh.2.2.1⟩
  exact ⟨{
    fields := ⟨o, a, s, t, i, k⟩
    objects_hu := hoHU
    arrows_hu := haHU
    source_hu := hsHU
    target_hu := htHU
    ident_hu := hiHU
    comp_hu := hkHU
    objects_exact := ho
    arrows_exact := ha
    source_exact := hs
    target_exact := ht
    ident_exact := hi
    comp_exact := hk
  }⟩

/-- Concrete readout of element objects: membership in `fields.objects`
is equivalent to the original represented fiber relation. -/
theorem element_objects_read (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) (c x : A) :
    Bin m 2 E.fields.objects c x ↔ (F.code.read m).fib c x :=
  bin_read S.theory.1.2.1 E.objects_exact c x

/-- Concrete readout of element arrows. -/
theorem element_arrows_read (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) (u x : A) :
    Bin m 2 E.fields.arrows u x ↔
      ∃ c, Graph2 m S.cat.target u c ∧ (F.code.read m).fib c x :=
  bin_read S.theory.1.2.1 E.arrows_exact u x

/-- The source field is an exact represented binary graph. -/
theorem element_source_read (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) (a o : A) :
    Graph2 m E.fields.source a o ↔
      ElementSourceRel S F E.fields.objects E.fields.arrows a o :=
  bin_read S.theory.1.2.1 E.source_exact a o

/-- The target field is an exact represented binary graph. -/
theorem element_target_read (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) (a o : A) :
    Graph2 m E.fields.target a o ↔
      ElementTargetRel S F E.fields.objects E.fields.arrows a o :=
  bin_read S.theory.1.2.1 E.target_exact a o

/-- The identity field is an exact represented binary graph. -/
theorem element_ident_read (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) (o a : A) :
    Graph2 m E.fields.ident o a ↔
      ElementIdentRel S F E.fields.objects E.fields.arrows o a :=
  bin_read S.theory.1.2.1 E.ident_exact o a

/-- The composite field is an exact represented ternary graph. -/
theorem element_comp_read (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) (g f h : A) :
    Graph3 m E.fields.comp g f h ↔
      ElementCompRel S F E.fields.arrows g f h :=
  ter_read S.theory.1.2.1 E.comp_exact g f h

/-- The represented target graph is an actual total and functional
`MapOn` between the new HU arrow and object containers. -/
theorem element_target_map (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    MapOn m E.fields.target E.fields.arrows E.fields.objects := by
  apply map_of_rel S.theory.1.2.1 E.target_exact
  · intro arrow obj h
    exact ⟨h.1, h.2.1⟩
  · intro arrow ha
    obtain ⟨u, x, hp, c, ht, hx⟩ := (E.arrows_exact arrow).mp ha
    obtain ⟨obj, hobjpair⟩ := exists_pair S.theory.1.2.1 c x
    have hobj : m 2 obj E.fields.objects :=
      (E.objects_exact obj).mpr ⟨c, x, hobjpair, hx⟩
    refine ⟨obj, ⟨ha, hobj, u, x, c, hp, hobjpair, ht⟩, ?_⟩
    intro obj' hobj'
    obtain ⟨_, _, u', x', c', hp', hobjpair', ht'⟩ := hobj'
    obtain ⟨hueq, hxeq⟩ := pair_coordinates hp hp'
    subst u'
    subst x'
    have hceq : c = c' := graph_functional S.laws.2.1 ht ht'
    subst c'
    exact pair_code_unique S.theory.1.1.ext1 hobjpair' hobjpair

/-- The represented source graph is total and functional, using the
presheaf's action-totality and uniqueness. -/
theorem element_source_map (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    MapOn m E.fields.source E.fields.arrows E.fields.objects := by
  apply map_of_rel S.theory.1.2.1 E.source_exact
  · intro arrow obj h
    exact ⟨h.1, h.2.1⟩
  · intro arrow ha
    obtain ⟨u, x, hp, c, ht, hx⟩ := (E.arrows_exact arrow).mp ha
    obtain ⟨d, hd, _⟩ := S.laws.1.2 u (graph_endpoints S.laws.2.1 ht).1
    have hhom : Hom m S.cat d c u := ⟨hd.2, ht⟩
    obtain ⟨y, hy, _⟩ := F.valid.law.total d c u x hhom hx
    have hfy : (F.code.read m).fib d y :=
      (act_output S.laws F.valid.law hhom hy).2
    obtain ⟨obj, hobjpair⟩ := exists_pair S.theory.1.2.1 d y
    have hobj : m 2 obj E.fields.objects :=
      (E.objects_exact obj).mpr ⟨d, y, hobjpair, hfy⟩
    refine ⟨obj, ⟨ha, hobj, u, x, d, y, hp, hobjpair, hd.2, hy⟩, ?_⟩
    intro obj' hobj'
    obtain ⟨_, _, u', x', d', y', hp', hobjpair', hs', hy'⟩ := hobj'
    obtain ⟨hueq, hxeq⟩ := pair_coordinates hp hp'
    subst u'
    subst x'
    have hdeq : d = d' := graph_functional S.laws.1 hd.2 hs'
    subst d'
    have hyeq : y = y' := act_unique F.valid.law hy hy'
    subst y'
    exact pair_code_unique S.theory.1.1.ext1 hobjpair' hobjpair

/-- The represented identity graph is total and functional. -/
theorem element_ident_map (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    MapOn m E.fields.ident E.fields.objects E.fields.arrows := by
  apply map_of_rel S.theory.1.2.1 E.ident_exact
  · intro obj arrow h
    exact ⟨h.1, h.2.1⟩
  · intro obj hobj
    obtain ⟨c, x, hp, hx⟩ := (E.objects_exact obj).mp hobj
    obtain ⟨i, hi, hom⟩ := ident_exists S.laws (F.valid.law.typedFib c x hx)
    obtain ⟨arrow, harrowpair⟩ := exists_pair S.theory.1.2.1 i x
    have ha : m 2 arrow E.fields.arrows :=
      (E.arrows_exact arrow).mpr ⟨i, x, harrowpair, c, hom.2, hx⟩
    refine ⟨arrow, ⟨hobj, ha, c, x, i, hp, harrowpair, hi⟩, ?_⟩
    intro arrow' harrow'
    obtain ⟨_, _, c', x', i', hp', harrowpair', hi'⟩ := harrow'
    obtain ⟨hceq, hxeq⟩ := pair_coordinates hp hp'
    subst c'
    subst x'
    have hieq : i = i' := ident_unique S.laws hi hi'
    subst i'
    exact pair_code_unique S.theory.1.1.ext1 harrowpair' harrowpair


/-- Members of the pullback sieve above the element `(c,x)` are exactly the
paired arrows `(u,x)` for `u` in a base sieve.  The codomain section stays
fixed: its restriction determines the source, but is NOT the arrow tag. -/
def LiftedSieveMember (m : Membership A) (s x arrow : A) : Prop :=
  ∃ u, Pair1 m u x arrow ∧ m 1 u s

/-- Each represented base sieve admits an actual HU lift at grade one,
using grade-two fixed comprehension and the already coded arrow container.
This is the exact sieve label needed for site transport. -/
theorem lifted_sieve_exists (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {c x s : A}
    (hx : (F.code.read m).fib c x) (hs : SieveOn m S.cat c s) :
    ∃ t, HU m t ∧ Rep m 1 t (LiftedSieveMember m s x) := by
  apply first_represent_arrow_subset (C := E.fields) S.theory E.arrows_hu
    (P := LiftedSieveMember m s x)
  · fo_fixed
  · intro arrow hh
    obtain ⟨u, hp, hu⟩ := hh
    obtain ⟨d, hhom⟩ := (hs.typed u hu).2
    exact (E.arrows_exact arrow).mpr ⟨u, x, hp, c, hhom.2, hx⟩

/-- A lifted first-membership sieve contains `(u,x)` exactly when the
base sieve contains `u`. -/
theorem lifted_sieve_mem_iff {s x t u arrow : A}
    (ht : Rep m 1 t (LiftedSieveMember m s x))
    (hp : Pair1 m u x arrow) :
    m 1 arrow t ↔ m 1 u s := by
  constructor
  · intro hh
    obtain ⟨v, hp', hv⟩ := (ht arrow).mp hh
    have h : v = u := (pair_coordinates hp' hp).1
    exact h ▸ hv
  · intro hu
    exact (ht arrow).mpr ⟨u, hp, hu⟩

/-- The exact candidate topology: a cover of `(c,x)` is the canonical
lift of one represented base cover of `c`.  The varying sieve `t` is
examined only through membership one, as required by `FCC₂`. -/
def ElementCoverRel (S : HUSite m) (F : HUPresheaf S)
    (obj t : A) : Prop :=
  ∃ c x s, Pair1 m c x obj ∧ (F.code.read m).fib c x ∧
    Covers m S.topology c s ∧ Rep m 1 t (LiftedSieveMember m s x)

/-- A single grade-two HU graph label simultaneously records all
canonical lifts of base covering sieves.  The Grothendieck topology axioms
for the new category are NOT inferred by this representation theorem. -/
theorem element_topology_label_exists (S : HUSite m) (F : HUPresheaf S) :
    ∃ J, HU m J ∧ ExactBin m 2 J (ElementCoverRel S F) := by
  have L := S.theory.1.1.levels 2 le_rfl
  have h : ∃ J, ExactBin m 2 J (ElementCoverRel S F) := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    dsimp [ElementCoverRel, LiftedSieveMember, Covers, ElementObjectRel]
    fo_fixed
  obtain ⟨J, hJ⟩ := h
  refine ⟨J, ?_, hJ⟩
  apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 hJ
  intro obj t hcover
  obtain ⟨c, x, s, hp, hx, hc, ht⟩ := hcover
  have hcHU : HU m c :=
    hu_member2 S.objects_hu (F.valid.law.typedFib c x hx)
  have hxHU : HU m x := presheaf_value_hu F.valid hx
  have hobjHU : HU m obj :=
    hu_pair L.comp L.uc S.theory.1.1.ext1 hcHU hxHU hp
  have hs : SieveOn m S.cat c s := (cover_typed S.topology_laws hc).2
  have htHU : HU m t := by
    apply hu_first_collection L.comp L.uc S.theory.1.1.ext1
    intro arrow harrow
    obtain ⟨u, hpair, hus⟩ := (ht arrow).mp harrow
    exact hu_pair L.comp L.uc S.theory.1.1.ext1
      (hu_member2 S.arrows_hu (hs.typed u hus).1) hxHU hpair
  exact ⟨hobjHU, htHU⟩

/-- The topology label's graph readout is precisely the transported
covering relation, with no quantification over external subsets. -/
theorem element_topology_label_read (S : HUSite m) (F : HUPresheaf S)
    {J : A} (hJ : ExactBin m 2 J (ElementCoverRel S F))
    (obj t : A) :
    Covers m J obj t ↔ ElementCoverRel S F obj t :=
  bin_read S.theory.1.2.1 hJ obj t


/-- All seven carrier labels (six category fields plus topology) are
represented uniformly, without adding axioms.  The structure deliberately
has no category-law or topology-law field: those remain to be proved. -/
structure ElementSiteLabels (S : HUSite m) (F : HUPresheaf S) where
  graph : ElementGraphCodes S F
  topology : A
  topology_hu : HU m topology
  topology_exact : ExactBin m 2 topology (ElementCoverRel S F)

/-- Existence of *all* seven first- and second-membership labels for the
category-of-elements site, before verification of the site axioms. -/
theorem element_site_labels_exist (S : HUSite m) (F : HUPresheaf S) :
    Nonempty (ElementSiteLabels S F) := by
  obtain ⟨graph⟩ := element_graph_codes_exist S F
  obtain ⟨J, hJHU, hJ⟩ := element_topology_label_exists S F
  exact ⟨⟨graph, J, hJHU, hJ⟩⟩

/-- A fixed representative for subsequent change-of-site work. -/
noncomputable def canonicalElementSiteLabels (S : HUSite m) (F : HUPresheaf S) :
    ElementSiteLabels S F :=
  Classical.choice (element_site_labels_exist S F)

/-- Three of the required `CatLaws` clauses already follow from the
explicit exact graph labels and from the old category/presheaf laws. -/
theorem element_site_first_three_cat_laws (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) :
    MapOn m E.graph.fields.source E.graph.fields.arrows E.graph.fields.objects ∧
    MapOn m E.graph.fields.target E.graph.fields.arrows E.graph.fields.objects ∧
    MapOn m E.graph.fields.ident E.graph.fields.objects E.graph.fields.arrows := by
  exact ⟨element_source_map S F E.graph,
    element_target_map S F E.graph, element_ident_map S F E.graph⟩

/-- Every covering sieve downstairs has a represented canonical lift
above every element of its base object, and that lift is a cover in the
new grade-two topology graph. -/
theorem element_base_cover_lifts (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) {c x s : A}
    (hx : (F.code.read m).fib c x) (hc : Covers m S.topology c s) :
    ∃ obj t, Pair1 m c x obj ∧ HU m t ∧ Covers m E.topology obj t := by
  obtain ⟨obj, hp⟩ := exists_pair S.theory.1.2.1 c x
  obtain ⟨t, htHU, ht⟩ :=
    lifted_sieve_exists S F E.graph hx (cover_typed S.topology_laws hc).2
  refine ⟨obj, t, hp, htHU, ?_⟩
  exact (element_topology_label_read S F E.topology_exact obj t).mpr
    ⟨c, x, s, hp, hx, hc, ht⟩

/-- A candidate covering pair has a correctly typed element object and
all of its sieve members are represented element arrows.  This is the
typing half of `TopologyOn.typed`; downward closure remains to be proved. -/
theorem element_cover_has_typed_arrows (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F) {obj t : A}
    (hc : Covers m E.topology obj t) :
    m 2 obj E.graph.fields.objects ∧ HU m t ∧
    ∀ arrow, m 1 arrow t → m 2 arrow E.graph.fields.arrows := by
  obtain ⟨c, x, s, hp, hx, hbase, ht⟩ :=
    (element_topology_label_read S F E.topology_exact obj t).mp hc
  have hobj : m 2 obj E.graph.fields.objects :=
    (E.graph.objects_exact obj).mpr ⟨c, x, hp, hx⟩
  obtain ⟨p, hpair, hmem⟩ := hc
  have htu : HU m t :=
    (hu_pair_coordinates (hu_member2 E.topology_hu hmem) hpair).2
  refine ⟨hobj, htu, ?_⟩
  intro arrow harr
  obtain ⟨u, hpair', hu⟩ := (ht arrow).mp harr
  obtain ⟨d, hhom⟩ := ((cover_typed S.topology_laws hbase).2.typed u hu).2
  exact (E.graph.arrows_exact arrow).mpr ⟨u, x, hpair', c, hhom.2, hx⟩

/-- The exact remaining bridge to the original site interface.  No proof
of either hypothesis is smuggled into `ElementSiteLabels`. -/
def ElementSiteLabels.asHUSite (S : HUSite m) (F : HUPresheaf S)
    (E : ElementSiteLabels S F)
    (hcat : CatLaws m E.graph.fields)
    (htop : TopologyOn m E.graph.fields E.topology) : HUSite m where
  theory := S.theory
  cat := E.graph.fields
  laws := hcat
  objects_hu := E.graph.objects_hu
  arrows_hu := E.graph.arrows_hu
  topology := E.topology
  topology_laws := htop


end MLEST.HUInfinity.ChangeOfSite
