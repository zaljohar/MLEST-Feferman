import MLEST.HUInfinity.SheafPointwiseLimits
import MLEST.HUInfinity.SheafPlusFunctor

/-!
# Finite-limit preservation by represented HU sheafification

The actual plus functor preserves the represented terminal, product,
and equalizer constructions. Its previously proved fiber comparisons are
converted into genuine categorical limit cones. Double plus is therefore
left exact, and its natural isomorphism with the chosen reflection proves
left exactness of the bundled sheafification functor itself.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A}

instance huPlus_preservesFiniteLimits (S : HUSite m) :
    PreservesFiniteLimits (huPlusFunctor S) := by
  apply hu_preservesFiniteLimits_of_pointwise
  · intro c hc
    change ∃! e, ((huPlus (huTerminal S)).code.read m).fib c e
    rw [huPlus_read]
    exact plus_terminal_fiber S.theory S.laws S.arrows_hu S.topology_laws
      (huTerminal S).valid (plusChoice (huTerminal S)).H
      (fun d hd => by
        rw [huTerminal_read]
        exact ⟨huZero S, ⟨hd, rfl⟩, fun y hy => hy.2⟩) hc
  · intro F G c x y hx hy
    change ((huPlus F).code.read m).fib c x at hx
    change ((huPlus G).code.read m).fib c y at hy
    rw [huPlus_read] at hx hy
    change ∃! z, ((huPlus (huProduct F G)).code.read m).fib c z ∧
      Ter m 2 (huPlusMap (huFst F G)).val c z x ∧
      Ter m 2 (huPlusMap (huSnd F G)).val c z y
    simp only [huPlus_read, huPlusMap_read]
    exact plus_product_fiber S.theory S.laws S.arrows_hu S.topology_laws
      F.valid G.valid (huProduct F G).valid (huProduct_read F G)
      (huFst F G).property (huSnd F G).property
      (huFst_read F G) (huSnd_read F G)
      (plusChoice (huProduct F G)).H (plusChoice F).H (plusChoice G).H hx hy
  · intro F G f g c x hx heq
    change ((huPlus F).code.read m).fib c x at hx
    rw [huPlus_read] at hx
    change ∃ y, Ter m 2 (huPlusMap f).val c x y ∧
      Ter m 2 (huPlusMap g).val c x y at heq
    simp only [huPlusMap_read] at heq
    change ∃! z, ((huPlus (huEqualizer f g)).code.read m).fib c z ∧
      Ter m 2 (huPlusMap (huEqualizerIncl f g)).val c z x
    simp only [huPlus_read, huPlusMap_read]
    exact plus_equalizer_fiber S.theory S.laws S.arrows_hu S.topology_laws
      F.valid G.valid (huEqualizer_read f g) f.property g.property
      (huEqualizerIncl f g).property (huEqualizerIncl_read f g)
      (plusChoice (huEqualizer f g)).H (plusChoice F).H (plusChoice G).H hx heq

instance huDoublePlus_preservesFiniteLimits (S : HUSite m) :
    PreservesFiniteLimits (huDoublePlusFunctor S) := by
  unfold huDoublePlusFunctor
  infer_instance

instance sheafificationInclusion_preservesFiniteLimits (S : HUSite m) :
    PreservesFiniteLimits (sheafificationFunctor S ⋙ sheafInclusion S) :=
  preservesFiniteLimits_of_natIso (huDoublePlusReflectionIso S)

/-- The actual bundled left adjoint preserves every finite limit. -/
instance sheafification_preservesFiniteLimits (S : HUSite m) :
    PreservesFiniteLimits (sheafificationFunctor S) :=
  preservesFiniteLimits_of_reflects_of_preserves
    (sheafificationFunctor S) (sheafInclusion S)

end MLEST.HUInfinity.Sheafification
