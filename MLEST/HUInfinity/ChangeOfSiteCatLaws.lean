import MLEST.HUInfinity.ChangeOfSiteCatCore

/-!
# Full represented category-law bridge (stage 6 draft)

This module proves the remaining structural equations from explicit pair
readouts.  No new class of MLEST objects is postulated.  The intended
endpoint is `element_graph_cat_laws : CatLaws m E.fields`.

This is a candidate proof script, NOT a Lean kernel verification report.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification

variable {A : Type} {m : Membership A}

/-- Decode an object pair known to belong to the represented element
object graph. -/
theorem element_object_pair_fiber (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o c x : A}
    (ho : m 2 o E.fields.objects) (hp : Pair1 m c x o) :
    (F.code.read m).fib c x := by
  obtain ⟨c', x', hp', hx'⟩ := (E.objects_exact o).mp ho
  obtain ⟨hc, hx⟩ := pair_coordinates hp hp'
  subst c'
  subst x'
  exact hx'

/-- Target of a represented arrow `(u,x)` is precisely the object `(c,x)`
whenever the original target of `u` is `c`. -/
theorem element_target_pair_iff (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {a u x c : A}
    (hp : Pair1 m u x a) (ht : Graph2 m S.cat.target u c)
    (hx : (F.code.read m).fib c x) (o : A) :
    Graph2 m E.fields.target a o ↔ Pair1 m c x o := by
  constructor
  · intro h
    obtain ⟨_, _, u', x', c', hp', ho', ht'⟩ :=
      (element_target_read S F E a o).mp h
    obtain ⟨hu, hx'⟩ := pair_coordinates hp hp'
    subst u'
    subst x'
    have hceq : c = c' := graph_functional S.laws.2.1 ht ht'
    subst c'
    exact ho'
  · intro hpo
    have ha : m 2 a E.fields.arrows :=
      (E.arrows_exact a).mpr ⟨u, x, hp, c, ht, hx⟩
    have ho : m 2 o E.fields.objects :=
      (E.objects_exact o).mpr ⟨c, x, hpo, hx⟩
    exact (element_target_read S F E a o).mpr
      ⟨ha, ho, u, x, c, hp, hpo, ht⟩

/-- Source of `(u,x)` is precisely `(d,y)` with `F(u)(x)=y`. -/
theorem element_source_pair_iff (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {a u x d c : A}
    (hp : Pair1 m u x a) (hu : Hom m S.cat d c u)
    (hx : (F.code.read m).fib c x) (o : A) :
    Graph2 m E.fields.source a o ↔
      ∃ y, Pair1 m d y o ∧ (F.code.read m).act u x y := by
  constructor
  · intro h
    obtain ⟨_, _, u', x', d', y, hp', ho', hs', hy'⟩ :=
      (element_source_read S F E a o).mp h
    obtain ⟨hu', hx'⟩ := pair_coordinates hp hp'
    subst u'
    subst x'
    have hdeq : d = d' := graph_functional S.laws.1 hu.1 hs'
    subst d'
    exact ⟨y, ho', hy'⟩
  · rintro ⟨y, hpo, hact⟩
    have hy : (F.code.read m).fib d y :=
      (act_output S.laws F.valid.law hu hact).2
    have ha : m 2 a E.fields.arrows :=
      (E.arrows_exact a).mpr ⟨u, x, hp, c, hu.2, hx⟩
    have ho : m 2 o E.fields.objects :=
      (E.objects_exact o).mpr ⟨d, y, hpo, hy⟩
    exact (element_source_read S F E a o).mpr
      ⟨ha, ho, u, x, d, y, hp, hpo, hu.1, hact⟩

/-- An represented identity arrow is a loop at its represented object. -/
theorem element_ident_loop (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) {o i : A}
    (hi : Graph2 m E.fields.ident o i) :
    Graph2 m E.fields.source i o ∧ Graph2 m E.fields.target i o := by
  obtain ⟨hom, har, c, x, j, hpo, hpi, hid⟩ :=
    (element_ident_read S F E o i).mp hi
  have hx := element_object_pair_fiber S F E hom hpo
  have hj : Hom m S.cat c c j := ident_hom S.laws hid
  have hs : Graph2 m E.fields.source i o :=
    (element_source_pair_iff S F E hpi hj hx o).mpr
      ⟨x, hpo, F.valid.law.ident c j x hid hx⟩
  have ht : Graph2 m E.fields.target i o :=
    (element_target_pair_iff S F E hpi hj.2 hx o).mpr hpo
  exact ⟨hs, ht⟩

/-- A represented left identity is a left identity for every arrow. -/
theorem element_left_identity (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    ∀ f o i, Graph2 m E.fields.target f o →
      Graph2 m E.fields.ident o i → Graph3 m E.fields.comp i f f := by
  intro f o i htarget hident
  obtain ⟨_, ho, u, x, c, hpf, hpo, ht⟩ :=
    (element_target_read S F E f o).mp htarget
  obtain ⟨_, _, c', x', j, hpo', hpi, hj⟩ :=
    (element_ident_read S F E o i).mp hident
  obtain ⟨hceq, hxeq⟩ := pair_coordinates hpo hpo'
  subst c'
  subst x'
  have hx := element_object_pair_fiber S F E ho hpo
  obtain ⟨d, hsu, _⟩ := S.laws.1.2 u
    (graph_endpoints S.laws.2.1 ht).1
  have hu : Hom m S.cat d c u := ⟨hsu.2, ht⟩
  have hjhom : Hom m S.cat c c j := ident_hom S.laws hj
  have hidco : Co m S.cat j u u := co_leftId S.laws hu hj
  exact element_comp_intro S F E hpi hpf hpf hu hjhom hidco
    (F.valid.law.ident c j x hj hx)

/-- A represented right identity is a right identity for every arrow. -/
theorem element_right_identity (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    ∀ f o i, Graph2 m E.fields.source f o →
      Graph2 m E.fields.ident o i → Graph3 m E.fields.comp f i f := by
  intro f o i hsource hident
  obtain ⟨_, _, u, x, d, z, hpf, hpo, hsu, hact⟩ :=
    (element_source_read S F E f o).mp hsource
  obtain ⟨_, _, d', z', j, hpo', hpi, hj⟩ :=
    (element_ident_read S F E o i).mp hident
  obtain ⟨hdeq, hzeq⟩ := pair_coordinates hpo hpo'
  subst d'
  subst z'
  obtain ⟨a, c, hu', _, _⟩ := F.valid.law.typedAct u x z hact
  have had : a = d := graph_functional S.laws.1 hu'.1 hsu
  subst a
  have hu : Hom m S.cat d c u := hu'
  have hjhom : Hom m S.cat d d j := ident_hom S.laws hj
  have hco : Co m S.cat u j u := co_rightId S.laws hu hj
  exact element_comp_intro S F E hpf hpi hpf hjhom hu hco hact

/-- Composition in the represented category is associative, because
its first coordinate is the original composite, and the second coordinate
is inherited from the codomain section. -/
theorem element_associative (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    ∀ k g f u v w z,
      Graph3 m E.fields.comp g f u →
      Graph3 m E.fields.comp k g v →
      Graph3 m E.fields.comp k u w →
      Graph3 m E.fields.comp v f z → w = z := by
  intro k g f u v w z hgu hkg hku hvf
  obtain ⟨_, _, _, bg, yg, bf, xf, bu, hpg, hpf, hpu, hco1, _⟩ :=
    (element_comp_read S F E g f u).mp hgu
  obtain ⟨_, _, _, bk, yk, bg', yg', bv, hpk, hpg', hpv, hco2, _⟩ :=
    (element_comp_read S F E k g v).mp hkg
  obtain ⟨_, _, _, bk', yk', bu', yu', bw, hpk', hpu', hpw, hco3, _⟩ :=
    (element_comp_read S F E k u w).mp hku
  obtain ⟨_, _, _, bv', yv', bf', xf', bz, hpv', hpf', hpz, hco4, _⟩ :=
    (element_comp_read S F E v f z).mp hvf
  have hgg := pair_coordinates hpg hpg'
  have hkk := pair_coordinates hpk hpk'
  have huu := pair_coordinates hpu hpu'
  have hvv := pair_coordinates hpv hpv'
  have hff := pair_coordinates hpf hpf'
  have hbg : bg = bg' := hgg.1
  have hyg : yg = yg' := hgg.2
  have hbk : bk = bk' := hkk.1
  have hyk : yk = yk' := hkk.2
  have hbu : bu = bu' := huu.1
  have hyu : yg = yu' := huu.2
  have hbv : bv = bv' := hvv.1
  have hyv : yk = yv' := hvv.2
  have hbf : bf = bf' := hff.1
  subst bg'
  subst yg'
  subst bk'
  subst yk'
  subst bu'
  subst yu'
  subst bv'
  subst yv'
  subst bf'
  have hbweq : bw = bz := co_assoc S.laws hco1 hco2 hco3 hco4
  subst bz
  exact pair_code_unique S.theory.1.1.ext1 hpw hpz

/-- Source and target of a represented composite agree with those of
its first and second factors. -/
theorem element_comp_endpoints (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) :
    ∀ g f h o, Graph3 m E.fields.comp g f h →
      (Graph2 m E.fields.source h o ↔ Graph2 m E.fields.source f o) ∧
      (Graph2 m E.fields.target h o ↔ Graph2 m E.fields.target g o) := by
  intro g f h o hcomp
  obtain ⟨_, _, _, v, y, u, x, w, hpg, hpf, hph, hco, hact⟩ :=
    (element_comp_read S F E g f h).mp hcomp
  obtain ⟨d, c, hv, hfy, hfx⟩ := F.valid.law.typedAct v y x hact
  obtain ⟨_, _, mid, htu, hsv⟩ := (co_exact S.laws hco).1
  have hmid : mid = d := graph_functional S.laws.1 hsv hv.1
  subst mid
  obtain ⟨a, ha, _⟩ := S.laws.1.2 u
    (graph_endpoints S.laws.2.1 htu).1
  have hu : Hom m S.cat a d u := ⟨ha.2, htu⟩
  have hw : Hom m S.cat a c w := co_hom S.laws hu hv hco
  have heq : ∀ z, (F.code.read m).act w y z ↔
      (F.code.read m).act u x z := by
    intro z
    constructor
    · intro hwz
      obtain ⟨q, hq, _⟩ := F.valid.law.total a d u x hu hfx
      have hwq : (F.code.read m).act w y q :=
        F.valid.law.comp v u w y x q hco hact hq
      have hzq : z = q := act_unique F.valid.law hwz hwq
      exact hzq ▸ hq
    · intro hz
      exact F.valid.law.comp v u w y x z hco hact hz
  constructor
  · have hh := element_source_pair_iff S F E hph hw hfy o
    have hf := element_source_pair_iff S F E hpf hu hfx o
    rw [hh, hf]
    constructor
    · rintro ⟨z, hp, hz⟩; exact ⟨z, hp, (heq z).mp hz⟩
    · rintro ⟨z, hp, hz⟩; exact ⟨z, hp, (heq z).mpr hz⟩
  · exact (element_target_pair_iff S F E hph hw.2 hfy o).trans
      (element_target_pair_iff S F E hpg hv.2 hfy o).symm

/-- The complete standard CatLaws predicate for the category of elements.
No separate category axiom is added; the laws derive from the original
category and the given represented presheaf. -/
theorem element_graph_cat_laws (S : HUSite m) (F : HUPresheaf S)
    (E : ElementGraphCodes S F) : CatLaws m E.fields := by
  exact ⟨element_source_map S F E,
    element_target_map S F E,
    element_ident_map S F E,
    element_comp_no_junk S F E,
    element_comp_total_unique S F E,
    element_comp_endpoints S F E,
    fun _ _ h => element_ident_loop S F E h,
    element_left_identity S F E,
    element_right_identity S F E,
    element_associative S F E⟩

end MLEST.HUInfinity.ChangeOfSite
