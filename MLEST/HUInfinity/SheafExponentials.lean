import MLEST.HUInfinity.SheafLimitData
import MLEST.MRPPT.Applications

/-!
# Actual HU exponentials of represented presheaves

Exponential sections are exact first-membership quadruple graphs on
the represented slice of the site. Their restrictions and total codes
are constructed at membership two by the existing fixed-container
comprehension. No external function family is made into an object.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

theorem hu_quad (comp : CompAt m 2) (uc : UCAt m 2) (ext : Ext m 1)
    {a b c d p : A} (ha : HU m a) (hb : HU m b) (hc : HU m c)
    (hd : HU m d) (hp : Quad1 m a b c d p) : HU m p := by
  obtain ⟨q, hq, hp⟩ := hp
  exact hu_pair comp uc ext ha (hu_triple comp uc ext hb hc hd hq) hp

theorem first_quad_code_exists (U : UnlimitedTheory m) {R : R4 A}
    (hdef : FixedDefAt m 2 (fun p => ∃ a b c d, Quad1 m a b c d p ∧ R a b c d))
    (hR : ∀ a b c d, R a b c d → HU m a ∧ HU m b ∧ HU m c ∧ HU m d) :
    ∃ s, HU m s ∧ ExactQuad m 1 s R := by
  have L2 := U.1.1.levels 2 le_rfl
  obtain ⟨s, hs⟩ := fixed_comprehend (U.2.1 2 le_rfl) hdef
  have hsu : HU m s := by
    apply hu_collection L2.comp L2.uc
    intro p hp
    obtain ⟨a, b, c, d, hq, hr⟩ := (hs p).mp hp
    obtain ⟨ha, hb, hc, hd⟩ := hR a b c d hr
    exact hu_quad L2.comp L2.uc U.1.1.ext1 ha hb hc hd hq
  exact ⟨s, hsu, fun p => (hu_uniform hsu p).trans (hs p)⟩

theorem first_quad_unique (ext : Ext m 1) {s t : A} {R : R4 A}
    (hs : ExactQuad m 1 s R) (ht : ExactQuad m 1 t R) : s = t :=
  ext s t (fun p => (hs p).trans (ht p).symm)

/-- A total natural section on the represented product of a representable
and F. Exactness excludes all non-quadruple members of the graph label. -/
def HUExpFib (m : Membership A) (C : CatFields A) (F G : PresheafCode A)
    (c s : A) : Prop :=
  Ob m C c ∧ ExactQuad m 1 s (Quad m 1 s) ∧
    SectionLaw m C (F.read m) (G.read m) c (Quad m 1 s) ∧
    TotalSection m C (F.read m) c (Quad m 1 s)

def HUExpAct (m : Membership A) (C : CatFields A) (F G : PresheafCode A)
    (u s t : A) : Prop :=
  ∃ c d, Hom m C c d u ∧ HUExpFib m C F G d s ∧ HUExpFib m C F G c t ∧
    ExactQuad m 1 t (Restr m C c u (Quad m 1 s))

def HUExpData (m : Membership A) (C : CatFields A) (F G : PresheafCode A) : PData A :=
  ⟨HUExpFib m C F G, HUExpAct m C F G⟩

theorem hu_exp_section_hu (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {F G : PresheafCode A} (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    {c s : A} (hs : HUExpFib m C F G c s) : HU m s := by
  have L2 := U.1.1.levels 2 le_rfl
  apply hu_first_collection L2.comp L2.uc U.1.1.ext1
  intro p hp
  obtain ⟨z, v, a, b, hq, hr⟩ := (hs.2.1 p).mp hp
  obtain ⟨hv, ha, hb⟩ := hs.2.2.1.typed z v a b hr
  exact hu_quad L2.comp L2.uc U.1.1.ext1
    (hu_member2 hC0 (HF.law.typedFib z a ha))
    (hu_member2 hC1 (graph_endpoints L.1 hv.1).1)
    (presheaf_value_hu HF ha) (presheaf_value_hu HG hb) hq

/-- Restriction preserves the totality and uniqueness of each section. -/
theorem total_section_restr {C : CatFields A} (L : CatLaws m C)
    {F : PData A} {c d u : A} {R : R4 A} (hu : Hom m C c d u)
    (hR : TotalSection m C F d R) : TotalSection m C F c (Restr m C c u R) := by
  intro z v a hv ha
  obtain ⟨w, hw, hwhom⟩ := co_exists L hv hu
  obtain ⟨b, hb, unique⟩ := hR z w a hwhom ha
  refine ⟨b, ⟨hv, w, hw, hb⟩, ?_⟩
  rintro b' ⟨_hv, w', hw', hb'⟩
  have eq : w' = w := co_unique L hw' hw
  subst w'
  exact unique b' hb'

theorem hu_exp_restrict_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {F G : PresheafCode A} (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    {c d u s : A} (hu : Hom m C c d u) (hs : HUExpFib m C F G d s) :
    ∃ t, HU m t ∧ HUExpFib m C F G c t ∧
      ExactQuad m 1 t (Restr m C c u (Quad m 1 s)) := by
  have law := restr_law L hu hs.2.2.1
  have total := total_section_restr L hu hs.2.2.2
  have hcoords : ∀ z v a b, Restr m C c u (Quad m 1 s) z v a b →
      HU m z ∧ HU m v ∧ HU m a ∧ HU m b := by
    intro z v a b h
    obtain ⟨hv, ha, hb⟩ := law.typed z v a b h
    exact ⟨hu_member2 hC0 (hom_objs L hv).1,
      hu_member2 hC1 (graph_endpoints L.1 hv.1).1,
      presheaf_value_hu HF ha, presheaf_value_hu HG hb⟩
  obtain ⟨t, htu, ht⟩ := first_quad_code_exists U (by fo_fixed) hcoords
  have read := quad_read_eq U.1.2.1 ht
  refine ⟨t, htu, ⟨(hom_objs L hu).1, ?_, ?_, ?_⟩, ht⟩
  · rw [read]
    exact ht
  · rw [read]
    exact law
  · rw [read]
    exact total

theorem hu_exp_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {F G : PresheafCode A} (HF : PresheafOn m C F) (HG : PresheafOn m C G) :
    PshLaw m C (HUExpData m C F G) := by
  constructor
  · intro c s hs
    exact hs.1
  · rintro u s t ⟨c, d, hu, hs, ht, _he⟩
    exact ⟨c, d, hu, hs, ht⟩
  · intro c d u s hu hs
    obtain ⟨t, _htu, ht, he⟩ := hu_exp_restrict_exists U L hC0 hC1 HF HG hu hs
    refine ⟨t, ⟨c, d, hu, hs, ht, he⟩, ?_⟩
    rintro t' ⟨c', d', hu', _hs', _ht', he'⟩
    obtain ⟨hc, hd⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    exact first_quad_unique U.1.1.ext1 he' he
  · intro c i s hi hs
    refine ⟨c, c, ident_hom L hi, hs, hs, ?_⟩
    rw [restr_id L hi hs.2.2.1]
    exact hs.2.1
  · rintro g f h s t r hgf ⟨b, c, hg, hs, ht, hst⟩
      ⟨a, b', hf, _ht', hr, htr⟩
    obtain ⟨_hg, _hf, x, hfx, hgx⟩ := (co_exact L hgf).1
    have eq : b' = b := (graph_functional L.2.1 hf.2 hfx).trans
      (graph_functional L.1 hg.1 hgx).symm
    subst b'
    refine ⟨a, c, co_hom L hf hg hgf, hs, hr, ?_⟩
    rw [quad_read_eq U.1.2.1 hst, restr_comp L hf hg hgf] at htr
    exact htr

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem hu_exponential_presheaf (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {F G : PresheafCode A} (HF : PresheafOn m C F) (HG : PresheafOn m C G) :
    ∃ E : PresheafCode A, PresheafOn m C E ∧ E.read m = HUExpData m C F G := by
  have L2 := U.1.1.levels 2 le_rfl
  have HFib : ∃ fib, ExactBin m 2 fib (HUExpFib m C F G) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨fib, hfib⟩ := HFib
  have HAct : ∃ act, ExactTer m 2 act (HUExpAct m C F G) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨act, hact⟩ := HAct
  have hfibu : HU m fib := by
    apply hu_exact_bin L2.comp L2.uc U.1.1.ext1 hfib
    intro c s hs
    exact ⟨hu_member2 hC0 hs.1, hu_exp_section_hu U L hC0 hC1 HF HG hs⟩
  have hactu : HU m act := by
    apply hu_exact_ter L2.comp L2.uc U.1.1.ext1 hact
    rintro u s t ⟨c, d, hu, hs, ht, _he⟩
    exact ⟨hu_member2 hC1 (graph_endpoints L.1 hu.1).1,
      hu_exp_section_hu U L hC0 hC1 HF HG hs, hu_exp_section_hu U L hC0 hC1 HF HG ht⟩
  let E : PresheafCode A := ⟨fib, act⟩
  have read : E.read m = HUExpData m C F G := readP_eq U.1.2.1 hfib hact
  refine ⟨E, ⟨hfibu, hactu, ?_, ?_, ?_⟩, read⟩
  · change ExactBin m 2 fib (E.read m).fib
    rw [read]
    exact hfib
  · change ExactTer m 2 act (E.read m).act
    rw [read]
    exact hact
  · rw [read]
    exact hu_exp_law U L hC0 hC1 HF HG

/-- Evaluation of a section at the identity arrow. -/
def HUEvaluate (m : Membership A) (C : CatFields A) (F G : PresheafCode A) : R4 A :=
  fun c s a b => HUExpFib m C F G c s ∧ (F.read m).fib c a ∧
    ∃ i, Id m C c i ∧ Quad m 1 s c i a b

def HUExpEval (m : Membership A) (C : CatFields A) (F G : PresheafCode A) : NRel A :=
  MapOf m (HUEvaluate m C F G)

theorem hu_evaluate_family {C : CatFields A} (L : CatLaws m C)
    {F G : PresheafCode A} (finite : FirstFiniteSets m) :
    FamilyLaw m C (HUExpData m C F G) (F.read m) (G.read m) (HUEvaluate m C F G) := by
  constructor
  · rintro c s a b ⟨hs, ha, i, hi, hr⟩
    exact ⟨hs, ha, (hs.2.2.1.typed c i a b hr).2.2⟩
  · rintro c d u s a b s' a' b' hu ⟨hs, ha, i, hi, hr⟩
      ⟨c', d', hu', _hs, hs', he⟩ hfa hgb
    obtain ⟨hc, hd⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    have hr' := hs.2.2.1.stable d c i u u a b a' b'
      hu (co_leftId L hu hi) hr hfa hgb
    obtain ⟨j, hj, hjhom⟩ := ident_exists L hs'.1
    exact ⟨hs', (hs'.2.2.1.typed c j a' b'
      ((quad_read finite he c j a' b').mpr
        ⟨hjhom, u, co_rightId L hu hj, hr'⟩)).2.1,
      j, hj, (quad_read finite he c j a' b').mpr
        ⟨hjhom, u, co_rightId L hu hj, hr'⟩⟩

theorem hu_evaluate_total {C : CatFields A} (L : CatLaws m C)
    {F G : PresheafCode A} :
    TotalFamily (HUExpData m C F G) (F.read m) (HUEvaluate m C F G) := by
  intro c s a hs ha
  obtain ⟨i, hi, hihom⟩ := ident_exists L hs.1
  obtain ⟨b, hb, unique⟩ := hs.2.2.2 c i a hihom ha
  refine ⟨b, ⟨hs, ha, i, hi, hb⟩, ?_⟩
  rintro b' ⟨_hs, _ha, i', hi', hb'⟩
  have eq : i' = i := ident_unique L hi' hi
  subst i'
  exact unique b' hb'

theorem hu_exp_eval_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) {F G : PresheafCode A} :
    NatLaw m C (ProdP m (HUExpData m C F G) (F.read m)) (G.read m)
      (HUExpEval m C F G) :=
  map_of_law U.1.1 L (hu_evaluate_family L U.1.2.1) (hu_evaluate_total L)

/-- Currying uses the exact first graph of the section obtained by
restricting the source value along every arrow into the base object. -/
def HUExpCurry (m : Membership A) (C : CatFields A)
    (X F G : PresheafCode A) (n : A) : NRel A :=
  fun c x s => (X.read m).fib c x ∧ HUExpFib m C F G c s ∧
    ExactQuad m 1 s (MLEST.MRPPT.Slice m C (X.read m) (FamilyOf m (Ter m 2 n)) c x)

theorem hu_exp_curry_total (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {X F G : PresheafCode A} (HX : PresheafOn m C X)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G) {n : A}
    (Hn : NatLaw m C (ProdP m (X.read m) (F.read m)) (G.read m) (Ter m 2 n))
    {c x : A} (hx : (X.read m).fib c x) : ∃! s, HUExpCurry m C X F G n c x s := by
  obtain ⟨HR, HT⟩ := family_of_law U.1.1 U.1.2.1 L Hn
  have law := slice_law L HX.law HR c x
  have hcoords : ∀ z v a b, MLEST.MRPPT.Slice m C (X.read m) (FamilyOf m (Ter m 2 n)) c x z v a b →
      HU m z ∧ HU m v ∧ HU m a ∧ HU m b := by
    intro z v a b h
    obtain ⟨hv, ha, hb⟩ := law.typed z v a b h
    exact ⟨hu_member2 hC0 (hom_objs L hv).1,
      hu_member2 hC1 (graph_endpoints L.1 hv.1).1,
      presheaf_value_hu HF ha, presheaf_value_hu HG hb⟩
  obtain ⟨s, _hsU, hs⟩ := first_quad_code_exists U (by fo_fixed) hcoords
  have read := quad_read_eq U.1.2.1 hs
  have total : TotalSection m C (F.read m) c (Quad m 1 s) := by
    intro z v a hv ha
    obtain ⟨y, hy, _uniqueX⟩ := HX.law.total z c v x hv hx
    obtain ⟨b, hb, unique⟩ := HT z y a (act_output L HX.law hv hy).2 ha
    refine ⟨b, (quad_read U.1.2.1 hs z v a b).mpr ⟨hv, y, hy, hb⟩, ?_⟩
    intro b' hb'
    obtain ⟨_hv, y', hy', hfamily⟩ := (quad_read U.1.2.1 hs z v a b').mp hb'
    have eq : y' = y := act_unique HX.law hy' hy
    subst y'
    exact unique b' hfamily
  have hsf : HUExpFib m C F G c s := by
    refine ⟨HX.law.typedFib c x hx, ?_, ?_, total⟩
    · rw [read]
      exact hs
    · rw [read]
      exact law
  exact ⟨s, ⟨hx, hsf, hs⟩, fun t ht => first_quad_unique U.1.1.ext1 ht.2.2 hs⟩

theorem hu_exp_curry_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {X F G : PresheafCode A} (HX : PresheafOn m C X)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G) {n : A}
    (Hn : NatLaw m C (ProdP m (X.read m) (F.read m)) (G.read m) (Ter m 2 n)) :
    NatLaw m C (X.read m) (HUExpData m C F G) (HUExpCurry m C X F G n) := by
  constructor
  · rintro c x s ⟨hx, hs, _he⟩
    exact ⟨hx, hs⟩
  · intro c x hx
    exact hu_exp_curry_total U L hC0 hC1 HX HF HG Hn hx
  · rintro c d u x x' s s' hu hxx' ⟨hx, hs, he⟩
      ⟨c', d', hu', _hs, hs', he'⟩
    obtain ⟨hc, hd⟩ := hom_ends L hu' hu
    subst c'
    subst d'
    rw [quad_read_eq U.1.2.1 he, slice_restr L HX.law hu hxx'] at he'
    exact ⟨(act_output L HX.law hu hxx').2, hs', he'⟩

/-- The plain graph formula for evaluation after a candidate curried map. -/
def HUExpUncurry (m : Membership A) (C : CatFields A)
    (F G : PresheafCode A) (q : NRel A) : NRel A :=
  fun c p b => ∃ x a s, Pair1 m x a p ∧ q c x s ∧ HUEvaluate m C F G c s a b

theorem hu_exp_uncurry_curry (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {X F G : PresheafCode A} (HX : PresheafOn m C X)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G) {n : A}
    (Hn : NatLaw m C (ProdP m (X.read m) (F.read m)) (G.read m) (Ter m 2 n)) :
    HUExpUncurry m C F G (HUExpCurry m C X F G n) = Ter m 2 n := by
  funext c p b
  apply propext
  constructor
  · rintro ⟨x, a, s, hp, hcurry, _hs, _ha, i, hi, hr⟩
    obtain ⟨_hiHom, y, hxy, p', hp', hn⟩ :=
      (quad_read U.1.2.1 hcurry.2.2 c i a b).mp hr
    have eq : y = x := act_unique HX.law hxy (HX.law.ident c i x hi hcurry.1)
    subst y
    have eqp : p' = p := pair_code_unique U.1.1.ext1 hp' hp
    exact eqp ▸ hn
  · intro hn
    obtain ⟨x, a, hp, hx, ha⟩ := (Hn.typed c p b hn).1
    obtain ⟨s, hs, _unique⟩ := hu_exp_curry_total U L hC0 hC1 HX HF HG Hn hx
    obtain ⟨i, hi, hiHom⟩ := ident_exists L (HX.law.typedFib c x hx)
    exact ⟨x, a, s, hp, hs, hs.2.1, ha, i, hi,
      (quad_read U.1.2.1 hs.2.2 c i a b).mpr
        ⟨hiHom, x, HX.law.ident c i x hi hx, p, hp, hn⟩⟩

theorem hu_exp_section_recovers (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {X F G : PresheafCode A} (HX : PresheafOn m C X)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G) {q : NRel A}
    (Hq : NatLaw m C (X.read m) (HUExpData m C F G) q)
    {c x s : A} (hqs : q c x s) :
    Quad m 1 s = MLEST.MRPPT.Slice m C (X.read m)
      (FamilyOf m (HUExpUncurry m C F G q)) c x := by
  have hx := (Hq.typed c x s hqs).1
  have hs := (Hq.typed c x s hqs).2
  have HE := hu_exp_law U L hC0 hC1 HF HG
  funext z v a b
  apply propext
  constructor
  · intro hr
    obtain ⟨hv, ha, _hb⟩ := hs.2.2.1.typed z v a b hr
    obtain ⟨y, hxy, _uniqueX⟩ := HX.law.total z c v x hv hx
    obtain ⟨t, hst, _uniqueE⟩ := HE.total z c v s hv hs
    have hqt := Hq.natural z c v x y s t hv hxy hqs hst
    obtain ⟨z', c', hv', _hs', ht, he⟩ := hst
    obtain ⟨hz, hc⟩ := hom_ends L hv' hv
    subst z'
    subst c'
    obtain ⟨i, hi, hihom⟩ := ident_exists L ht.1
    obtain ⟨p, hp⟩ := exists_pair U.1.2.1 y a
    exact ⟨hv, y, hxy, p, hp, y, a, t, hp, hqt, ht, ha, i, hi,
      (quad_read U.1.2.1 he z i a b).mpr ⟨hihom, v, co_rightId L hv hi, hr⟩⟩
  · rintro ⟨hv, y, hxy, p, hp, y', a', t, hp', hqt, _ht, _ha, i, hi, hr⟩
    obtain ⟨hyy, haa⟩ := pair_coordinates hp hp'
    subst y'
    subst a'
    obtain ⟨t', hst', _uniqueE⟩ := HE.total z c v s hv hs
    have hqt' := Hq.natural z c v x y s t' hv hxy hqs hst'
    have eq : t = t' := nat_unique Hq hqt hqt'
    subst t'
    obtain ⟨z', c', hv', _hs', _ht', he⟩ := hst'
    obtain ⟨hz, hc⟩ := hom_ends L hv' hv
    subst z'
    subst c'
    obtain ⟨_hiHom, w, hw, hwr⟩ := (quad_read U.1.2.1 he z i a b).mp hr
    have eqw : w = v := co_unique L hw (co_rightId L hv hi)
    exact eqw ▸ hwr

/-- Evaluation determines a natural map into the actual exponential.
The uniqueness statement applies even before asking for a graph code. -/
theorem hu_exp_uncurry_injective (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {X F G : PresheafCode A} (HX : PresheafOn m C X)
    (HF : PresheafOn m C F) (HG : PresheafOn m C G) {q r : NRel A}
    (Hq : NatLaw m C (X.read m) (HUExpData m C F G) q)
    (Hr : NatLaw m C (X.read m) (HUExpData m C F G) r)
    (he : HUExpUncurry m C F G q = HUExpUncurry m C F G r) : q = r := by
  have agrees {c x s t : A} (hs : q c x s) (ht : r c x t) : s = t := by
    have hsread := hu_exp_section_recovers U L hC0 hC1 HX HF HG Hq hs
    have htread := hu_exp_section_recovers U L hC0 hC1 HX HF HG Hr ht
    have eq : Quad m 1 s = Quad m 1 t := hsread.trans (by rw [he]; exact htread.symm)
    have exactS := (Hq.typed c x s hs).2.2.1
    have exactT := (Hr.typed c x t ht).2.2.1
    rw [← eq] at exactT
    exact first_quad_unique U.1.1.ext1 exactS exactT
  funext c x s
  apply propext
  constructor
  · intro hs
    obtain ⟨t, ht, _unique⟩ := Hr.total c x (Hq.typed c x s hs).1
    exact (agrees hs ht).symm ▸ ht
  · intro hs
    obtain ⟨t, ht, _unique⟩ := Hq.total c x (Hr.typed c x s hs).1
    exact agrees ht hs ▸ ht

open CategoryTheory

variable {S : HUSite m}

noncomputable def huExponential (F G : HUPresheaf S) : HUPresheaf S :=
  let h := hu_exponential_presheaf S.theory S.laws S.objects_hu S.arrows_hu F.valid G.valid
  ⟨Classical.choose h, (Classical.choose_spec h).1⟩

theorem huExponential_read (F G : HUPresheaf S) :
    (huExponential F G).code.read m = HUExpData m S.cat F.code G.code :=
  (Classical.choose_spec
    (hu_exponential_presheaf S.theory S.laws S.objects_hu S.arrows_hu F.valid G.valid)).2

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def huEvaluation (F G : HUPresheaf S) : huProduct (huExponential F G) F ⟶ G :=
  huHomOfRelation (HUExpEval m S.cat F.code G.code)
    (by rw [huProduct_read, huExponential_read]; exact hu_exp_eval_law S.theory S.laws)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huEvaluation_read (F G : HUPresheaf S) (c p b : A) :
    Ter m 2 (huEvaluation F G).val c p b ↔ HUExpEval m S.cat F.code G.code c p b :=
  huHomOfRelation_read _ _ _ c p b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
noncomputable def huCurry {X F G : HUPresheaf S} (n : huProduct X F ⟶ G) :
    X ⟶ huExponential F G :=
  huHomOfRelation (HUExpCurry m S.cat X.code F.code G.code n.val)
    (by
      rw [huExponential_read]
      apply hu_exp_curry_law S.theory S.laws S.objects_hu S.arrows_hu X.valid F.valid G.valid
      have law := n.property.law
      rw [huProduct_read] at law
      exact law)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huCurry_read {X F G : HUPresheaf S} (n : huProduct X F ⟶ G) (c x s : A) :
    Ter m 2 (huCurry n).val c x s ↔ HUExpCurry m S.cat X.code F.code G.code n.val c x s :=
  huHomOfRelation_read _ _ _ c x s

noncomputable def huUncurry {X F G : HUPresheaf S} (q : X ⟶ huExponential F G) :
    huProduct X F ⟶ G :=
  huProdLift (huFst X F ≫ q) (huSnd X F) ≫ huEvaluation F G

theorem huUncurry_read {X F G : HUPresheaf S} (q : X ⟶ huExponential F G)
    (c p b : A) : Ter m 2 (huUncurry q).val c p b ↔
      HUExpUncurry m S.cat F.code G.code (Ter m 2 q.val) c p b := by
  unfold huUncurry
  rw [hu_comp_read]
  constructor
  · rintro ⟨z, hz, hzb⟩
    obtain ⟨s, a, hqs, hpa, hpz⟩ := (huProdLift_read _ _ c p z).mp hz
    obtain ⟨x, hpx, hxs⟩ := (hu_comp_read _ _ c p s).mp hqs
    obtain ⟨a', hp, hx, ha⟩ := (huFst_read X F c p x).mp hpx
    obtain ⟨x', hp', _hx', _ha'⟩ := (huSnd_read X F c p a).mp hpa
    have eq : a' = a := (pair_coordinates hp hp').2
    subst a'
    obtain ⟨s', a', hpz', heval⟩ := (huEvaluation_read F G c z b).mp hzb
    obtain ⟨hs, ha'⟩ := pair_coordinates hpz hpz'
    subst s'
    subst a'
    exact ⟨x, a, s, hp, hxs, heval⟩
  · rintro ⟨x, a, s, hp, hxs, heval⟩
    have hx := (q.property.law.typed c x s hxs).1
    have ha := heval.2.1
    obtain ⟨z, hpz⟩ := exists_pair S.theory.1.2.1 s a
    refine ⟨z, (huProdLift_read _ _ c p z).mpr ⟨s, a, ?_, ?_, hpz⟩,
      (huEvaluation_read F G c z b).mpr ⟨s, a, hpz, heval⟩⟩
    · exact (hu_comp_read _ _ c p s).mpr
        ⟨x, (huFst_read X F c p x).mpr ⟨a, hp, hx, ha⟩, hxs⟩
    · exact (huSnd_read X F c p a).mpr ⟨x, hp, hx, ha⟩

theorem huUncurry_huCurry {X F G : HUPresheaf S} (n : huProduct X F ⟶ G) :
    huUncurry (huCurry n) = n := by
  have law := n.property.law
  rw [huProduct_read] at law
  have he := hu_exp_uncurry_curry S.theory S.laws S.objects_hu S.arrows_hu
    X.valid F.valid G.valid law
  have hq : Ter m 2 (huCurry n).val = HUExpCurry m S.cat X.code F.code G.code n.val := by
    funext c x s
    exact propext (huCurry_read n c x s)
  apply hu_hom_ext
  intro c p b
  rw [huUncurry_read, hq, he]

theorem huUncurry_injective {X F G : HUPresheaf S}
    {q r : X ⟶ huExponential F G} (he : huUncurry q = huUncurry r) : q = r := by
  have hq := q.property.law
  have hr := r.property.law
  rw [huExponential_read] at hq hr
  have hread : HUExpUncurry m S.cat F.code G.code (Ter m 2 q.val) =
      HUExpUncurry m S.cat F.code G.code (Ter m 2 r.val) := by
    funext c p b
    exact propext ((huUncurry_read q c p b).symm.trans
      (by rw [he]; exact huUncurry_read r c p b))
  have eq := hu_exp_uncurry_injective S.theory S.laws S.objects_hu S.arrows_hu
    X.valid F.valid G.valid hq hr hread
  apply hu_hom_ext
  intro c x s
  rw [eq]

theorem huCurry_huUncurry {X F G : HUPresheaf S} (q : X ⟶ huExponential F G) :
    huCurry (huUncurry q) = q := huUncurry_injective (huUncurry_huCurry _)

/-- A bijection between represented morphism labels, not between arbitrary
external functions. Both directions are actual grade-two HU graphs. -/
noncomputable def huExponentialEquiv (X F G : HUPresheaf S) :
    (huProduct X F ⟶ G) ≃ (X ⟶ huExponential F G) where
  toFun := huCurry
  invFun := huUncurry
  left_inv := huUncurry_huCurry
  right_inv := huCurry_huUncurry

end MLEST.HUInfinity.Sheafification
