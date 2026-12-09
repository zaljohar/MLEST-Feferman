import HUMeasurableCylinder
import Mathlib.SetTheory.Cardinal.Regular

namespace MLEST.HUInfinity.MeasurableCylinder
open Filter
open scoped Cardinal Filter

/-- The measurable assumption gives exactly the regularity required by
the closed-stage argument. -/
theorem regular_of_measure {δ : Cardinal.{0}} (U : Ultrafilter δ.ord.ToType)
    (uncountable : Cardinal.aleph0 < δ) (complete : CompleteBelow U δ)
    (nonprincipal : ∀ a : δ.ord.ToType, ∀ᶠ b in (↑U : Filter δ.ord.ToType), b ≠ a) :
    δ.IsRegular := by
  refine ⟨uncountable.le, le_of_not_gt ?_⟩
  intro h
  obtain ⟨s, hs, hcard⟩ := Order.exists_cof_eq (α := δ.ord.ToType)
  have hcof : Order.cof δ.ord.ToType = δ.ord.cof := by
    rw [← Ordinal.cof_type, Ordinal.type_toType]
  have small : #s < δ := by rwa [hcard, hcof]
  have tails := complete s small (fun x y => x.val < y)
    (fun x => measurable_ordinal_tails U uncountable.le complete nonprincipal x.val)
  obtain ⟨i, hi⟩ := tails.exists
  obtain ⟨j, hj, hij⟩ := hs i
  exact (not_lt_of_ge hij) (hi ⟨j, hj⟩)

/-- A family of fewer than δ stage indices is strictly bounded at a
regular initial ordinal. -/
theorem small_family_stage_bound {δ : Cardinal.{0}} (regular : δ.IsRegular)
    {J : Type} (small : #J < δ) (f : J → δ.ord.ToType) :
    ∃ i : δ.ord.ToType, ∀ j, f j < i := by
  have hcof : Order.cof δ.ord.ToType = δ := by
    rw [← Ordinal.cof_type, Ordinal.type_toType, regular.cof_ord]
  have h : ¬ IsCofinal (Set.range f) := by
    intro hc
    exact (not_le_of_gt (Cardinal.mk_range_le.trans_lt small)) (hcof ▸ Order.cof_le hc)
  obtain ⟨i, hi⟩ := not_isCofinal_iff.mp h
  exact ⟨i, fun j => hi (f j) ⟨j, rfl⟩⟩

end MLEST.HUInfinity.MeasurableCylinder

#print axioms MLEST.HUInfinity.MeasurableCylinder.regular_of_measure
