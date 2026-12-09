import MLEST.HUInfinity.SheafPlusUnit
import MLEST.HUInfinity.SheafMorphisms

/-!
# The represented universal mapping property of plus

For a map from F to a sheaf B, the value on a plus class is the unique
amalgamation of the image of any representing matching family. Independence
of representatives, naturality, the unit equation, and uniqueness are proved
before the actual finite-formula graph is packaged as a natural map.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT MLEST.HUInfinity.SheafQuotients

variable {A : Type} {m : Membership A}

def PlusFactor (m : Membership A) (C : CatFields A) (B : PresheafCode A)
    (n M p c e y : A) : Prop :=
  ∃ z s f, m 2 z M ∧ Triple1 m c s f z ∧ Graph2 m p z e ∧
    MappedAmalgamates m C B n c f y

theorem plus_factor_typed {C : CatFields A} {B : PresheafCode A}
    {n M p c e y : A} (h : PlusFactor m C B n M p c e y) :
    PlusFiber m M p c e ∧ (B.read m).fib c y := by
  obtain ⟨z, s, f, hz, ht, hpz, hy⟩ := h
  exact ⟨⟨z, s, f, hz, ht, hpz⟩, hy.1⟩

theorem plus_factor_unique (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F B : PresheafCode A} (hJ : TopologyOn m C J)
    (HB : PresheafOn m C B) (sheafB : IsSheaf m C J B)
    {n : A} (Hn : NaturalCode m C F B n) (H : PlusObjectOn m C J F M r q p)
    {c e y y' : A} (hy : PlusFactor m C B n M p c e y)
    (hy' : PlusFactor m C B n M p c e y') : y = y' := by
  obtain ⟨z, s, f, hz, ht, hpz, ham⟩ := hy
  obtain ⟨w, t, g, hw, htw, hpw, ham'⟩ := hy'
  have hlocal := (plus_projection_eq_iff_local U H hpz hpw ht htw).mp rfl
  exact mapped_amalgamates_local_equal U L hC1 hJ HB (sheaf_isSeparated sheafB)
    Hn (matching_object_at H.matching hz ht).2
    (matching_object_at H.matching hw htw).2 hlocal ham ham'

theorem plus_factor_total (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    (sheafB : IsSheaf m C J B) {n : A} (Hn : NaturalCode m C F B n)
    (H : PlusObjectOn m C J F M r q p) {c e : A}
    (he : PlusFiber m M p c e) : ∃! y, PlusFactor m C B n M p c e y := by
  obtain ⟨z, s, f, hz, ht, hpz⟩ := he
  obtain ⟨hcover, Hf⟩ := matching_object_at H.matching hz ht
  obtain ⟨y, hy, _unique⟩ := mapped_amalgamation_exists_unique U L hC1 HF HB
    sheafB Hn hcover Hf
  have hfactor : PlusFactor m C B n M p c e y := ⟨z, s, f, hz, ht, hpz, hy⟩
  exact ⟨y, hfactor, fun y' hy' => plus_factor_unique U L hC1 hJ HB sheafB
    Hn H hy' hfactor⟩

theorem plus_factor_natural (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    {n : A} (Hn : NaturalCode m C F B n) (H : PlusObjectOn m C J F M r q p)
    {c d u e e' y y' : A} (hu : Hom m C d c u)
    (hee : PlusAct m C M p u e e') (he : PlusFactor m C B n M p c e y)
    (hyy : (B.read m).act u y y') : PlusFactor m C B n M p d e' y' := by
  obtain ⟨z, s, f, hz, ht, hpz, hy⟩ := he
  obtain ⟨hcover, Hf⟩ := matching_object_at H.matching hz ht
  obtain ⟨t, hpb, htcover⟩ := hJ.pullback d c u s hu hcover
  obtain ⟨g, _hgU, Hg, read⟩ := matching_restrict_exists U L hC1 HF hu Hf hpb
  obtain ⟨w, htw⟩ := exists_triple U.1.2.1 d t g
  have hw : m 2 w M := (H.matching w).mpr ⟨d, t, g, htw, htcover, Hg⟩
  obtain ⟨e'', he'', _unique⟩ := H.quotient.projection.2 w hw
  have hact := plus_act_of_restriction hu hz ht hw htw hpb read hpz he''.2
  have eq : e'' = e' := plus_act_unique U L hJ H hact hee
  subst e''
  exact ⟨w, t, g, hw, htw, he''.2,
    mapped_amalgamates_restrict L HB Hn hu Hf read hy hyy⟩

theorem plus_factor_law (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    (sheafB : IsSheaf m C J B) {n : A} (Hn : NaturalCode m C F B n)
    (H : PlusObjectOn m C J F M r q p) :
    NatLaw m C (PlusData m C M p) (B.read m) (PlusFactor m C B n M p) := by
  constructor
  · intro c e y h
    exact plus_factor_typed h
  · intro c e he
    exact plus_factor_total U L hC1 hJ HF HB sheafB Hn H he
  · intro c d u e e' y y' hu hee he hyy
    exact plus_factor_natural U L hC1 hJ HF HB Hn H hu hee he hyy

theorem plus_factor_on_unit {C : CatFields A} (L : CatLaws m C)
    {F B : PresheafCode A} (HB : PresheafOn m C B)
    {n M p c x e y : A} (Hn : NaturalCode m C F B n)
    (he : PlusUnit m C F M p c x e) (hny : Ter m 2 n c x y) :
    PlusFactor m C B n M p c e y := by
  obtain ⟨_hx, s, f, z, _hs, read, hz, ht, hpz⟩ := he
  have hy : (B.read m).fib c y := (Hn.law.typed c x y hny).2
  refine ⟨z, s, f, hz, ht, hpz, hy, ?_⟩
  intro d u x' a hu hfx' hna
  have hxx' := ((read u x').mp hfx').2
  obtain ⟨a', ha', _unique⟩ := HB.law.total d c u y hu hy
  have hna' := Hn.law.natural d c u x x' y a' hu hxx' hny ha'
  have eq : a' = a := nat_unique Hn.law hna' hna
  exact eq ▸ ha'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem hu_plus_factor_code (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    (sheafB : IsSheaf m C J B) {n : A} (Hn : NaturalCode m C F B n)
    (H : PlusObjectOn m C J F M r q p) (hG : G.read m = PlusData m C M p) :
    ∃ b, NaturalCode m C G B b ∧
      ∀ c e y, Ter m 2 b c e y ↔ PlusFactor m C B n M p c e y := by
  have L2 := U.1.1.levels 2 le_rfl
  have Hb : ∃ b, ExactTer m 2 b (PlusFactor m C B n M p) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨b, hb⟩ := Hb
  have hbu : HU m b := by
    apply hu_exact_ter L2.comp L2.uc U.1.1.ext1 hb
    intro c e y h
    obtain ⟨he, hy⟩ := plus_factor_typed h
    exact ⟨hu_member2 hC0 (plus_fiber_typed hJ H he).1,
      hu_member2 H.object_hu (plus_fiber_typed hJ H he).2, presheaf_value_hu HB hy⟩
  have read : ∀ c e y, Ter m 2 b c e y ↔ PlusFactor m C B n M p c e y :=
    ter_read U.1.2.1 hb
  have eq : Ter m 2 b = PlusFactor m C B n M p := by
    funext c e y
    exact propext (read c e y)
  refine ⟨b, ⟨hbu, ?_, ?_⟩, read⟩
  · rw [eq]
    exact hb
  · rw [eq, hG]
    exact plus_factor_law U L hC1 hJ HF HB sheafB Hn H

theorem plus_factor_unit_equation (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    (sheafB : IsSheaf m C J B) {n eta b : A} (Hn : NaturalCode m C F B n)
    (H : PlusObjectOn m C J F M r q p)
    (heta : ∀ c x e, Ter m 2 eta c x e ↔ PlusUnit m C F M p c x e)
    (hb : ∀ c e y, Ter m 2 b c e y ↔ PlusFactor m C B n M p c e y) :
    CompositeCode m eta b n := by
  intro c x y
  constructor
  · intro hny
    obtain ⟨e, he⟩ := plus_unit_exists U L hC1 hJ HF H (Hn.law.typed c x y hny).1
    exact ⟨e, (heta c x e).mpr he,
      (hb c e y).mpr (plus_factor_on_unit L HB Hn he hny)⟩
  · rintro ⟨e, he, hby⟩
    have hunit := (heta c x e).mp he
    obtain ⟨y', hny', _unique⟩ := Hn.law.total c x hunit.1
    have hfactor := plus_factor_on_unit L HB Hn hunit hny'
    have eq : y = y' := plus_factor_unique U L hC1 hJ HB sheafB Hn H
      ((hb c e y).mp hby) hfactor
    exact eq.symm ▸ hny'

/-- Extensionality of the actual exact ternary labels of natural maps. -/
theorem natural_code_ext (U : UnlimitedTheory m) {C : CatFields A}
    {F G : PresheafCode A} {a b : A} (Ha : NaturalCode m C F G a)
    (Hb : NaturalCode m C F G b)
    (he : ∀ c x y, Ter m 2 a c x y ↔ Ter m 2 b c x y) : a = b := by
  apply (U.1.1.levels 2 le_rfl).ext a b
  intro z
  constructor
  · intro hz
    obtain ⟨c, x, y, ht, h⟩ := (Ha.exact z).mp hz
    exact (Hb.exact z).mpr ⟨c, x, y, ht, (he c x y).mp h⟩
  · intro hz
    obtain ⟨c, x, y, ht, h⟩ := (Hb.exact z).mp hz
    exact (Ha.exact z).mpr ⟨c, x, y, ht, (he c x y).mpr h⟩

/-- An extension along the unit glues the image of each representative. -/
theorem plus_factor_of_extension (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows) {J M r q p : A}
    {F G B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    {n eta k : A} (Hn : NaturalCode m C F B n)
    (H : PlusObjectOn m C J F M r q p) (hG : G.read m = PlusData m C M p)
    (heta : ∀ c x e, Ter m 2 eta c x e ↔ PlusUnit m C F M p c x e)
    (Hk : NaturalCode m C G B k) (equation : CompositeCode m eta k n)
    {c e y : A} (hky : Ter m 2 k c e y) : PlusFactor m C B n M p c e y := by
  have htyped := Hk.law.typed c e y hky
  have he : PlusFiber m M p c e := by
    have he' := htyped.1
    rw [hG] at he'
    exact he'
  obtain ⟨z, s, f, hz, ht, hpz⟩ := he
  refine ⟨z, s, f, hz, ht, hpz, htyped.2, ?_⟩
  intro d u x a hu hfx hna
  have he : PlusFiber m M p c e := ⟨z, s, f, hz, ht, hpz⟩
  obtain ⟨e', hee', _unique⟩ := plus_act_total U L hC1 hJ HF H hu he
  have hunit := plus_local_section U L hC1 hJ HF H hu ht hpz hfx hee'
  obtain ⟨a', ha', _uniqueB⟩ := HB.law.total d c u y hu htyped.2
  have hGact : (G.read m).act u e e' := by
    rw [hG]
    exact hee'
  have hk' := Hk.law.natural d c u e e' y a' hu hGact hky ha'
  have hna' : Ter m 2 n d x a' :=
    (equation d x a').mpr ⟨e', (heta d x e').mpr hunit, hk'⟩
  have eq : a' = a := nat_unique Hn.law hna' hna
  exact eq ▸ ha'

/-- The full represented universal property of the plus unit for sheaf
targets. The factor is a literal HU graph label, unique as a label. -/
theorem plus_universal (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    {J M r q p : A} {F G B : PresheafCode A} (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (HB : PresheafOn m C B)
    (sheafB : IsSheaf m C J B) {n eta : A} (Hn : NaturalCode m C F B n)
    (H : PlusObjectOn m C J F M r q p) (hG : G.read m = PlusData m C M p)
    (heta : ∀ c x e, Ter m 2 eta c x e ↔ PlusUnit m C F M p c x e) :
    ∃! b, NaturalCode m C G B b ∧ CompositeCode m eta b n := by
  obtain ⟨b, Hb, read⟩ := hu_plus_factor_code U L hC0 hC1 hJ HF HB sheafB Hn H hG
  have equation : CompositeCode m eta b n :=
    plus_factor_unit_equation U L hC1 hJ HF HB sheafB Hn H heta read
  refine ⟨b, ⟨Hb, equation⟩, ?_⟩
  intro k Hk
  apply natural_code_ext U Hk.1 Hb
  intro c e y
  rw [read]
  constructor
  · intro hky
    exact plus_factor_of_extension U L hC1 hJ HF HB Hn H hG heta Hk.1 Hk.2 hky
  · intro hy
    have he := (plus_factor_typed hy).1
    have hGe : (G.read m).fib c e := by
      rw [hG]
      exact he
    obtain ⟨y', hky', _unique⟩ := Hk.1.law.total c e hGe
    have hy' := plus_factor_of_extension U L hC1 hJ HF HB Hn H hG heta Hk.1 Hk.2 hky'
    have eq : y' = y := plus_factor_unique U L hC1 hJ HB sheafB Hn H hy' hy
    exact eq ▸ hky'

end MLEST.HUInfinity.Sheafification
