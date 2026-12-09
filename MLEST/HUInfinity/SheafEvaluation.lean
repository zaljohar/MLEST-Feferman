import MLEST.HUInfinity.SheafPointwise
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Fiber evaluation and represented finite limits

Evaluation reads the actual represented fiber and graph of each object
and morphism. It preserves the constructed terminal, pair and equalizer
objects, hence all finite limits. No arbitrary external map is inserted
as a morphism of the represented category.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits
open CategoryTheory.ConcreteCategory

variable {A : Type} {m : Membership A} {S : HUSite m}

noncomputable def fiberFunctor (S : HUSite m) (c : A) (_hc : Ob m S.cat c) :
    HUPresheaf S ⥤ Type where
  obj F := Fiber F c
  map f := ↾(homApp f c)
  map_id F := by
    apply ConcreteCategory.hom_ext
    intro x
    exact homApp_id F c x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact homApp_comp f g c x

theorem fiber_product_unique (F G : HUPresheaf S) (c : A)
    (x : Fiber F c) (y : Fiber G c) :
    ∃! p : Fiber (huProduct F G) c,
      homApp (huFst F G) c p = x ∧ homApp (huSnd F G) c p = y := by
  obtain ⟨p, hp⟩ := exists_pair S.theory.1.2.1 x.val y.val
  have hpf : ((huProduct F G).code.read m).fib c p := by
    rw [huProduct_read]
    exact ⟨x.val, y.val, hp, x.property, y.property⟩
  let pp : Fiber (huProduct F G) c := ⟨p, hpf⟩
  have hfst : homApp (huFst F G) c pp = x :=
    (homApp_eq_iff _ _ _ _).mpr
      ((huFst_read F G c p x.val).mpr ⟨y.val, hp, x.property, y.property⟩)
  have hsnd : homApp (huSnd F G) c pp = y :=
    (homApp_eq_iff _ _ _ _).mpr
      ((huSnd_read F G c p y.val).mpr ⟨x.val, hp, x.property, y.property⟩)
  refine ⟨pp, ⟨hfst, hsnd⟩, ?_⟩
  rintro p' ⟨hfst', hsnd'⟩
  obtain ⟨z, hpz, _hx, _hz⟩ := (huFst_read F G c p'.val x.val).mp
    ((homApp_eq_iff _ _ _ _).mp hfst')
  obtain ⟨w, hpw, _hw, _hy⟩ := (huSnd_read F G c p'.val y.val).mp
    ((homApp_eq_iff _ _ _ _).mp hsnd')
  have hz : z = y.val := (pair_coordinates hpz hpw).2
  subst z
  exact Subtype.ext (pair_code_unique S.theory.1.1.ext1 hpz hp)

theorem fiber_equalizer_unique {F G : HUPresheaf S} (f g : F ⟶ G)
    (c : A) (x : Fiber F c) (he : homApp f c x = homApp g c x) :
    ∃! y : Fiber (huEqualizer f g) c, homApp (huEqualizerIncl f g) c y = x := by
  have hxe : ((huEqualizer f g).code.read m).fib c x.val := by
    rw [huEqualizer_read]
    exact ⟨x.property, (homApp f c x).val, homApp_spec f c x,
      (homApp_eq_iff g c x (homApp f c x)).mp he.symm⟩
  let xx : Fiber (huEqualizer f g) c := ⟨x.val, hxe⟩
  have hxx : homApp (huEqualizerIncl f g) c xx = x :=
    (homApp_eq_iff _ _ _ _).mpr ((huEqualizerIncl_read f g c x.val x.val).mpr ⟨hxe, rfl⟩)
  refine ⟨xx, hxx, ?_⟩
  intro y hy
  have hv := ((huEqualizerIncl_read f g c y.val x.val).mp
    ((homApp_eq_iff _ _ _ _).mp hy)).2
  exact Subtype.ext hv.symm

noncomputable def fiber_terminal_isTerminal (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) : IsTerminal (Fiber (huTerminal S) c) := by
  refine (Types.isTerminalEquivUnique _).symm ?_
  refine ⟨⟨huZero S, ?_⟩, ?_⟩
  · rw [huTerminal_read]
    exact ⟨hc, rfl⟩
  · intro x
    apply Subtype.ext
    have hx := Eq.mp (congrArg (fun D : PData A => D.fib c x.val)
      (huTerminal_read S)) x.property
    exact hx.2

noncomputable def fiber_product_isLimit (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) (F G : HUPresheaf S) :
    IsLimit (BinaryFan.mk ((fiberFunctor S c hc).map (huFst F G))
      ((fiberFunctor S c hc).map (huSnd F G))) := by
  apply BinaryFan.isLimitMk
    (fun s => ↾fun x => Classical.choose (fiber_product_unique F G c (s.fst x) (s.snd x)))
  · intro s
    apply ConcreteCategory.hom_ext
    intro x
    exact (Classical.choose_spec (fiber_product_unique F G c (s.fst x) (s.snd x))).1.1
  · intro s
    apply ConcreteCategory.hom_ext
    intro x
    exact (Classical.choose_spec (fiber_product_unique F G c (s.fst x) (s.snd x))).1.2
  · intro s t hfst hsnd
    apply ConcreteCategory.hom_ext
    intro x
    exact (Classical.choose_spec (fiber_product_unique F G c (s.fst x) (s.snd x))).2
      (t x) ⟨congr_hom hfst x, congr_hom hsnd x⟩

instance fiberFunctor_preservesTerminal (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) :
    PreservesLimit (Functor.empty.{0} (HUPresheaf S)) (fiberFunctor S c hc) := by
  apply preservesLimit_of_preserves_limit_cone (huTerminal_isTerminal S)
  exact (isLimitMapConeEmptyConeEquiv _ _).symm (fiber_terminal_isTerminal S c hc)

instance fiberFunctor_preservesPair (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) (F G : HUPresheaf S) :
    PreservesLimit (pair F G) (fiberFunctor S c hc) := by
  apply preservesLimit_of_preserves_limit_cone (huProduct_isLimit F G)
  exact (isLimitMapConeBinaryFanEquiv _ _ _).symm (fiber_product_isLimit S c hc F G)

instance fiberFunctor_preservesEqualizer (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) {F G : HUPresheaf S} (f g : F ⟶ G) :
    PreservesLimit (parallelPair f g) (fiberFunctor S c hc) := by
  apply preservesLimit_of_preserves_limit_cone (huEqualizer_isLimit f g)
  refine (isLimitMapConeForkEquiv _ _).symm ?_
  apply Types.typeEqualizerOfUnique
  intro x hx
  exact fiber_equalizer_unique f g c x hx

instance fiberFunctor_preservesFiniteLimits (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) : PreservesFiniteLimits (fiberFunctor S c hc) := by
  letI : PreservesLimitsOfShape (Discrete WalkingPair) (fiberFunctor S c hc) := {
    preservesLimit := fun {K} => by
      letI := fiberFunctor_preservesPair S c hc
        (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram (fiberFunctor S c hc) (diagramIsoPair K).symm }
  letI : PreservesLimitsOfShape (Discrete PEmpty) (fiberFunctor S c hc) :=
    preservesLimitsOfShape_pempty_of_preservesTerminal _
  letI : PreservesFiniteProducts (fiberFunctor S c hc) :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal _
  letI : PreservesLimitsOfShape WalkingParallelPair (fiberFunctor S c hc) := {
    preservesLimit := fun {K} => by
      letI := fiberFunctor_preservesEqualizer S c hc
        (K.map WalkingParallelPairHom.left) (K.map WalkingParallelPairHom.right)
      exact preservesLimit_of_iso_diagram (fiberFunctor S c hc) (diagramIsoParallelPair K).symm }
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts _

noncomputable abbrev sheafFiberFunctor (S : HUSite m) (c : A) (hc : Ob m S.cat c) :
    HUSheaf S ⥤ Type := sheafInclusion S ⋙ fiberFunctor S c hc

instance sheafFiberFunctor_preservesFiniteLimits (S : HUSite m) (c : A)
    (hc : Ob m S.cat c) : PreservesFiniteLimits (sheafFiberFunctor S c hc) := inferInstance

/-- Arbitrary categorical sheaf pullbacks have the expected unique
fiberwise lifting property, derived from preservation of finite limits. -/
theorem sheaf_pullback_fiber {P X Y Z : HUSheaf S}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {k : Y ⟶ Z}
    (H : IsPullback f g h k) (c : A) (hc : Ob m S.cat c)
    (x : Fiber X.obj c) (y : Fiber Y.obj c)
    (he : homApp h.hom c x = homApp k.hom c y) :
    ∃! z : Fiber P.obj c, homApp f.hom c z = x ∧ homApp g.hom c z = y := by
  have HP := H.map (sheafFiberFunctor S c hc)
  obtain ⟨z, hz⟩ := Types.exists_of_isPullback HP x y he
  refine ⟨z, hz, ?_⟩
  rintro w ⟨hwx, hwy⟩
  exact Types.ext_of_isPullback HP (hwx.trans hz.1.symm) (hwy.trans hz.2.symm)

end MLEST.HUInfinity.Sheafification
