import MLEST.HUInfinity.SheafPointwise
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Pointwise criteria for represented HU finite limits

The comparison maps below are the actual represented maps into the
constructed terminal, product, and equalizer objects. Pointwise bijectivity
produces represented inverses by `hu_iso_of_bijective`; no arbitrary
external map is inserted into the category.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A} {S : HUSite m}

noncomputable def hu_isTerminal_of_fibers (T : HUPresheaf S)
    (h : ∀ c, Ob m S.cat c → ∃! x, (T.code.read m).fib c x) : IsTerminal T := by
  haveI : IsIso (huToTerminal T) := hu_iso_of_bijective _ (by
    intro c
    constructor
    · intro x y _he
      obtain ⟨z, _hz, unique⟩ := h c (T.valid.law.typedFib c x.val x.property)
      exact Subtype.ext ((unique x.val x.property).trans (unique y.val y.property).symm)
    · intro y
      have hy : Ob m S.cat c ∧ y.val = huZero S :=
        Eq.mp (congrArg (fun D : PData A => D.fib c y.val) (huTerminal_read S)) y.property
      obtain ⟨x, hx, _unique⟩ := h c hy.1
      exact ⟨⟨x, hx⟩, (homApp_eq_iff _ _ _ _).mpr
        ((huToTerminal_read T c x y.val).mpr ⟨hx, hy.2⟩)⟩)
  exact (huTerminal_isTerminal S).ofIso (asIso (huToTerminal T)).symm

theorem hu_binary_comparison_bijective {P F G : HUPresheaf S}
    (f : P ⟶ F) (g : P ⟶ G)
    (h : ∀ c x y, (F.code.read m).fib c x → (G.code.read m).fib c y →
      ∃! z, (P.code.read m).fib c z ∧ Ter m 2 f.val c z x ∧ Ter m 2 g.val c z y)
    (c : A) : Function.Bijective (homApp (huProdLift f g) c) := by
  constructor
  · intro z w he
    obtain ⟨x, y, hzF, hzG, hp⟩ := (huProdLift_read f g c z.val _).mp
      (homApp_spec (huProdLift f g) c z)
    have hw : Ter m 2 (huProdLift f g).val c w.val (homApp (huProdLift f g) c z).val :=
      (homApp_eq_iff _ _ _ _).mp he.symm
    obtain ⟨x', y', hwF, hwG, hp'⟩ := (huProdLift_read f g c w.val _).mp hw
    obtain ⟨ex, ey⟩ := pair_coordinates hp hp'
    subst x'
    subst y'
    obtain ⟨v, _hv, unique⟩ := h c x y
      (f.property.law.typed c z.val x hzF).2 (g.property.law.typed c z.val y hzG).2
    exact Subtype.ext ((unique z.val ⟨z.property, hzF, hzG⟩).trans
      (unique w.val ⟨w.property, hwF, hwG⟩).symm)
  · intro p
    have hp : (ProdP m (F.code.read m) (G.code.read m)).fib c p.val :=
      huProduct_read F G ▸ p.property
    obtain ⟨x, y, hpair, hx, hy⟩ := hp
    obtain ⟨z, hz, _unique⟩ := h c x y hx hy
    exact ⟨⟨z, hz.1⟩, (homApp_eq_iff _ _ _ _).mpr
      ((huProdLift_read f g c z p.val).mpr ⟨x, y, hz.2.1, hz.2.2, hpair⟩)⟩

noncomputable def hu_binaryFan_isLimit_of_fibers {P F G : HUPresheaf S}
    (f : P ⟶ F) (g : P ⟶ G)
    (h : ∀ c x y, (F.code.read m).fib c x → (G.code.read m).fib c y →
      ∃! z, (P.code.read m).fib c z ∧ Ter m 2 f.val c z x ∧ Ter m 2 g.val c z y) :
    IsLimit (BinaryFan.mk f g) := by
  haveI : IsIso (huProdLift f g) :=
    hu_iso_of_bijective _ (hu_binary_comparison_bijective f g h)
  haveI : IsIso ((huProduct_isLimit F G).lift (BinaryFan.mk f g)) :=
    inferInstanceAs (IsIso (huProdLift f g))
  exact (huProduct_isLimit F G).ofPointIso

theorem hu_equalizer_comparison_bijective {E F G : HUPresheaf S}
    (f g : F ⟶ G) (i : E ⟶ F) (hi : i ≫ f = i ≫ g)
    (h : ∀ c x, (F.code.read m).fib c x →
      AgreeAt (Ter m 2 f.val) (Ter m 2 g.val) c x →
      ∃! z, (E.code.read m).fib c z ∧ Ter m 2 i.val c z x)
    (c : A) : Function.Bijective (homApp (huEqualizerLift f g i hi) c) := by
  let k := huEqualizerLift f g i hi
  constructor
  · intro z w he
    have hx : (EqualizerData f g).fib c (homApp k c z).val :=
      huEqualizer_read f g ▸ (homApp k c z).property
    obtain ⟨v, _hv, unique⟩ := h c (homApp k c z).val hx.1 hx.2
    have hz : Ter m 2 i.val c z.val (homApp k c z).val := homApp_spec k c z
    have hw : Ter m 2 i.val c w.val (homApp k c z).val :=
      (homApp_eq_iff k c w (homApp k c z)).mp he.symm
    exact Subtype.ext ((unique z.val ⟨z.property, hz⟩).trans
      (unique w.val ⟨w.property, hw⟩).symm)
  · intro x
    have hx : (EqualizerData f g).fib c x.val := huEqualizer_read f g ▸ x.property
    obtain ⟨z, hz, _unique⟩ := h c x.val hx.1 hx.2
    exact ⟨⟨z, hz.1⟩, (homApp_eq_iff k c ⟨z, hz.1⟩ x).mpr hz.2⟩

noncomputable def hu_fork_isLimit_of_fibers {E F G : HUPresheaf S}
    (f g : F ⟶ G) (i : E ⟶ F) (hi : i ≫ f = i ≫ g)
    (h : ∀ c x, (F.code.read m).fib c x →
      AgreeAt (Ter m 2 f.val) (Ter m 2 g.val) c x →
      ∃! z, (E.code.read m).fib c z ∧ Ter m 2 i.val c z x) :
    IsLimit (Fork.ofι i hi) := by
  haveI : IsIso (huEqualizerLift f g i hi) :=
    hu_iso_of_bijective _ (hu_equalizer_comparison_bijective f g i hi h)
  haveI : IsIso ((huEqualizer_isLimit f g).lift (Fork.ofι i hi)) :=
    inferInstanceAs (IsIso (huEqualizerLift f g i hi))
  exact (huEqualizer_isLimit f g).ofPointIso

/-- Pointwise comparisons for the three explicitly constructed limit
shapes imply preservation of every finite categorical limit. -/
theorem hu_preservesFiniteLimits_of_pointwise (K : HUPresheaf S ⥤ HUPresheaf S)
    (hT : ∀ c, Ob m S.cat c → ∃! x, ((K.obj (huTerminal S)).code.read m).fib c x)
    (hP : ∀ (F G : HUPresheaf S) c x y,
      ((K.obj F).code.read m).fib c x → ((K.obj G).code.read m).fib c y →
      ∃! z, ((K.obj (huProduct F G)).code.read m).fib c z ∧
        Ter m 2 (K.map (huFst F G)).val c z x ∧
        Ter m 2 (K.map (huSnd F G)).val c z y)
    (hE : ∀ {F G : HUPresheaf S} (f g : F ⟶ G) c x,
      ((K.obj F).code.read m).fib c x →
      AgreeAt (Ter m 2 (K.map f).val) (Ter m 2 (K.map g).val) c x →
      ∃! z, ((K.obj (huEqualizer f g)).code.read m).fib c z ∧
        Ter m 2 (K.map (huEqualizerIncl f g)).val c z x) : PreservesFiniteLimits K := by
  letI hterminal : PreservesLimit (Functor.empty (HUPresheaf S)) K :=
    preservesLimit_of_preserves_limit_cone (huTerminal_isTerminal S)
      ((isLimitMapConeEmptyConeEquiv K (huTerminal S)).symm
        (hu_isTerminal_of_fibers _ hT))
  have hpair (F G : HUPresheaf S) : PreservesLimit (pair F G) K :=
    preservesLimit_of_preserves_limit_cone (huProduct_isLimit F G)
      ((isLimitMapConeBinaryFanEquiv K (huFst F G) (huSnd F G)).symm
        (hu_binaryFan_isLimit_of_fibers _ _ (hP F G)))
  letI hbinary : PreservesLimitsOfShape (Discrete WalkingPair) K := by
    constructor
    intro D
    letI := hpair (D.obj ⟨WalkingPair.left⟩) (D.obj ⟨WalkingPair.right⟩)
    exact preservesLimit_of_iso_diagram K (diagramIsoPair D).symm
  have hparallel {F G : HUPresheaf S} (f g : F ⟶ G) :
      PreservesLimit (parallelPair f g) K := by
    apply preservesLimit_of_preserves_limit_cone (huEqualizer_isLimit f g)
    exact (isLimitMapConeForkEquiv K (huEqualizer_condition f g)).symm
      (hu_fork_isLimit_of_fibers _ _ _ _ (hE f g))
  letI hequalizers : PreservesLimitsOfShape WalkingParallelPair K := by
    constructor
    intro D
    letI := hparallel (D.map WalkingParallelPairHom.left) (D.map WalkingParallelPairHom.right)
    exact preservesLimit_of_iso_diagram K (diagramIsoParallelPair D).symm
  letI hempty : PreservesLimitsOfShape (Discrete PEmpty.{1}) K :=
    preservesLimitsOfShape_pempty_of_preservesTerminal K
  letI hfiniteproducts : PreservesFiniteProducts K := .of_preserves_binary_and_terminal K
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts K

end MLEST.HUInfinity.Sheafification
