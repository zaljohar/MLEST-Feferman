import MLEST.HUInfinity.SheafRestrictions

/-!
# Represented images of matching families

A represented natural map sends a represented matching family to an actual
HU matching graph. Amalgamations of that image are specified without choosing
its graph label as an extra parameter. These lemmas are the construction
steps for the universal mapping property of the plus operation.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

def MappedMatchingRead (m : Membership A) (C : CatFields A)
    (n c f u y : A) : Prop :=
  ∃ d x, Hom m C d c u ∧ FirstGraph2 m f u x ∧ Ter m 2 n d x y

theorem matching_map_exists (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC1 : HU m C.arrows)
    {F G : PresheafCode A} (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    {n c s f : A} (Hn : NaturalCode m C F G n)
    (Hf : Matching m C F c s f) :
    ∃ g, HU m g ∧ Matching m C G c s g ∧
      ∀ u y, FirstGraph2 m g u y ↔ MappedMatchingRead m C n c f u y := by
  let R : A → A → Prop := MappedMatchingRead m C n c f
  have hdef : FixedDefAt m 2 (fun p => ∃ u y, Pair1 m u y p ∧ R u y) := by
    dsimp [R, MappedMatchingRead]
    fo_fixed
  have hcoords : ∀ u y, R u y → HU m u ∧ HU m y := by
    rintro u y ⟨d, x, hu, _hx, hn⟩
    exact ⟨hu_member2 hC1 (graph_endpoints L.1 hu.1).1,
      presheaf_value_hu HG (Hn.law.typed d x y hn).2⟩
  obtain ⟨g, hgU, hg, read⟩ := first_binary_code_exists U hdef hcoords
  refine ⟨g, hgU, ?_, read⟩
  constructor
  · exact Hf.sieve
  · intro p hp
    obtain ⟨u, y, hpair, d, x, hu, hx, hn⟩ := (hg p).mp hp
    exact ⟨u, y, hpair, (matching_read_typed Hf hx).1,
      d, hu, (Hn.law.typed d x y hn).2⟩
  · intro u hus
    obtain ⟨_ha, d, hu⟩ := Hf.sieve.typed u hus
    obtain ⟨x, hx, _unique⟩ := Hf.total u hus
    obtain ⟨y, hy, _uniqueN⟩ := Hn.law.total d x (matching_read_at L Hf hu hx).2
    refine ⟨y, (read u y).mpr ⟨d, x, hu, hx, hy⟩, ?_⟩
    intro y' hy'
    obtain ⟨d', x', hu', hx', hn'⟩ := (read u y').mp hy'
    have hed : d' = d := (hom_ends L hu' hu).1
    subst d'
    have hex : x' = x := matching_read_unique Hf hx' hx
    subst x'
    exact nat_unique Hn.law hn' hy
  · intro d e u v w y y' hu hv hw hus hgy hGy
    obtain ⟨d', x, hu', hx, hn⟩ := (read u y).mp hgy
    have hed : d' = d := (hom_ends L hu' hu).1
    subst d'
    obtain ⟨x', hxx', _unique⟩ := HF.law.total e d v x hv
      (matching_read_at L Hf hu hx).2
    have hfx' := Hf.compatible d e u v w x x' hu hv hw hus hx hxx'
    have hny' := Hn.law.natural e d v x x' y y' hv hxx' hn hGy
    exact (read w y').mpr ⟨e, x', co_hom L hv hu hw, hfx', hny'⟩

/-- An output section glues the image of the supplied source matching
family. The varying matching graph is read only at grade one. -/
def MappedAmalgamates (m : Membership A) (C : CatFields A)
    (G : PresheafCode A) (n c f y : A) : Prop :=
  (G.read m).fib c y ∧ ∀ d u x z,
    Hom m C d c u → FirstGraph2 m f u x → Ter m 2 n d x z →
      (G.read m).act u y z

theorem mapped_amalgamates_iff {C : CatFields A} {F G : PresheafCode A}
    {n c s f g y : A} (Hf : Matching m C F c s f)
    (read : ∀ u z, FirstGraph2 m g u z ↔ MappedMatchingRead m C n c f u z) :
    Amalgamates m C G c s g y ↔ MappedAmalgamates m C G n c f y := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro d u x z hu hx hn
    exact h.2 u z (matching_read_typed Hf hx).1
      ((read u z).mpr ⟨d, x, hu, hx, hn⟩)
  · intro h
    refine ⟨h.1, ?_⟩
    intro u z _hus hgz
    obtain ⟨d, x, hu, hx, hn⟩ := (read u z).mp hgz
    exact h.2 d u x z hu hx hn

theorem mapped_amalgamation_exists_unique (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J : A} {F G : PresheafCode A} (HF : PresheafOn m C F)
    (HG : PresheafOn m C G) (sheafG : IsSheaf m C J G)
    {n c s f : A} (Hn : NaturalCode m C F G n)
    (hcover : Covers m J c s) (Hf : Matching m C F c s f) :
    ∃! y, MappedAmalgamates m C G n c f y := by
  obtain ⟨g, _hgU, Hg, read⟩ := matching_map_exists U L hC1 HF HG Hn Hf
  obtain ⟨y, hy, unique⟩ := sheafG c s g hcover Hg
  exact ⟨y, (mapped_amalgamates_iff Hf read).mp hy,
    fun z hz => unique z ((mapped_amalgamates_iff Hf read).mpr hz)⟩

/-- Locally equivalent source families have the same glued image section
in a separated target. This is the quotient invariance of the factor map. -/
theorem mapped_amalgamates_local_equal (U : UnlimitedTheory m)
    {C : CatFields A} (L : CatLaws m C) (hC1 : HU m C.arrows)
    {J : A} (hJ : TopologyOn m C J) {F G : PresheafCode A}
    (HG : PresheafOn m C G) (sepG : IsSeparated m C J G)
    {n c s f t g y z : A} (Hn : NaturalCode m C F G n)
    (Hf : Matching m C F c s f) (Hg : Matching m C F c t g)
    (hlocal : LocalRefinement m J c s f t g)
    (hy : MappedAmalgamates m C G n c f y)
    (hz : MappedAmalgamates m C G n c g z) : y = z := by
  obtain ⟨i, hi, his, _hit, agree⟩ := hlocal
  apply separated_local_equality U L hC1 hJ HG sepG hi hy.1 hz.1
  intro u a hui
  obtain ⟨_ha, d, hu⟩ := (cover_typed hJ hi).2.typed u hui
  obtain ⟨x, hx, _unique⟩ := Hf.total u (his u hui)
  obtain ⟨v, hv, _uniqueN⟩ := Hn.law.total d x (matching_read_at L Hf hu hx).2
  have hya := hy.2 d u x v hu hx hv
  have hza := hz.2 d u x v hu ((agree u x hui).mp hx) hv
  constructor
  · intro h
    have eq : a = v := act_unique HG.law h hya
    exact eq.symm ▸ hza
  · intro h
    have eq : a = v := act_unique HG.law h hza
    exact eq.symm ▸ hya

/-- Restricting an amalgamation glues the image of the restricted matching
family. This is the naturality calculation for the descended factor. -/
theorem mapped_amalgamates_restrict {C : CatFields A} (L : CatLaws m C)
    {F G : PresheafCode A} (HG : PresheafOn m C G)
    {n c d u s f t g y y' : A} (Hn : NaturalCode m C F G n)
    (hu : Hom m C d c u) (Hf : Matching m C F c s f)
    (read : ∀ v x, FirstGraph2 m g v x ↔ RestrictedMatchingRead m C u t f v x)
    (hy : MappedAmalgamates m C G n c f y) (hy' : (G.read m).act u y y') :
    MappedAmalgamates m C G n d g y' := by
  refine ⟨(act_output L HG.law hu hy').2, ?_⟩
  intro e v x z hv hx hn
  obtain ⟨_hvt, w, hw, hfx⟩ := (read v x).mp hx
  have hwHom := co_hom L hv hu hw
  have hwz := hy.2 e w x z hwHom hfx hn
  obtain ⟨z', hz', _unique⟩ := HG.law.total e d v y' hv
    (act_output L HG.law hu hy').2
  have hwz' := HG.law.comp u v w y y' z' hw hy' hz'
  have eq : z' = z := act_unique HG.law hwz' hwz
  exact eq ▸ hz'

end MLEST.HUInfinity.Sheafification
