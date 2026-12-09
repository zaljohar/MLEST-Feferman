import HUMeasurableDiagram
import MLEST.HUInfinity.ERFinal
import MLEST.HUInfinity.SheafTopos

noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal Filter
open scoped Filter
open MeasurableCylinder (CompleteBelow)

/-- The original complete two-level checkpoint and HU NNO, using the
measurable shift for the ground array. -/
theorem hu_two_level_of_measurable_measure (δ : Cardinal.{0}) (hδ : aleph0 < δ)
    (U : Ultrafilter δ.ord.ToType) (complete : CompleteBelow U δ)
    (nonprincipal : ∀ a : δ.ord.ToType, ∀ᶠ b in (↑U : Filter δ.ord.ToType), b ≠ a) :
    HUTwoLevelExists := by
  classical
  let κ : Cardinal.{0} := (2 : Cardinal) ^ δ
  have hκ : aleph0 ≤ κ := hδ.le.trans (Cardinal.cantor δ).le
  let beta := LargeSeed.height κ
  have hbeta : Ordinal.omega0 + Ordinal.omega0 ≤ beta := LargeSeed.height_large κ hκ
  have hcof : aleph0 < beta.cof := by
    rw [LargeSeed.height_cofinality κ hκ]
    exact hκ.trans_lt (Order.lt_succ κ)
  letI : Nonempty (LargeSeed.Carrier beta) := ⟨LargeSeed.universal beta hbeta⟩
  obtain ⟨s,hs⟩ := LargeSeed.exists_first_nno beta hbeta hcof
  let n := LargeSeed.numbers beta hbeta
  let z := LargeSeed.numeral beta hbeta 0
  let seed : Set (LargeSeed.Carrier beta) := Set.range (![n,z,s] : Fin 3 → _)
  have hseed : #seed ≤ κ :=
    Cardinal.mk_range_le.trans (Cardinal.mk_le_aleph0.trans hκ)
  obtain ⟨G,hkeep⟩ := exists_large_array (LargeSeed.membership beta) κ δ hκ hδ.le
    (Cardinal.cantor δ).le (two_power_closed δ hδ.le).le (Cardinal.mk_ord_toType δ)
    (LargeSeed.ext_one beta) (LargeSeed.represent_le κ hκ) seed hseed
  have hn : ∀ i, n ∈ (G.stage i).hull := fun i => hkeep i ⟨0,rfl⟩
  have hz : ∀ i, z ∈ (G.stage i).hull := fun i => hkeep i ⟨1,rfl⟩
  have hsucc : ∀ i, s ∈ (G.stage i).hull := fun i => hkeep i ⟨2,rfl⟩
  let Laws := G.theoryLaws hδ.le
    ⟨LargeSeed.universal beta hbeta,LargeSeed.mem_universal beta hbeta⟩
    (LargeSeed.first_powersets beta hbeta (LargeSeed.height_limit κ hκ))
    (LargeSeed.first_induction beta hbeta)
  let N := LargeSeed.standardNumerals beta hbeta
  let i₀ : δ.ord.ToType := Classical.choice
    (Cardinal.nonempty_ord_toType (ne_of_gt (Cardinal.aleph0_pos.trans hδ)))
  let names := withNNONames (G.fixedArithmeticNames N hδ i₀)
    (G.labelNode n) (G.labelNode z) (G.labelNode s)
  have hnames : ∀ i, ER.ArithmeticSyntax.stageVal names (G.indexNode i) =
      G.arithmeticTuple i (G.stageNumerals N hδ i) (G.arithmetic_seeds N hδ i) := by
    intro i
    rw [withNNONames_stageVal]
    exact G.fixedArithmeticNames_tuple N hδ i₀ i
  have Arith := G.arithmeticLaws_of_tuple (G.stageNumerals N hδ)
    (G.arithmetic_seeds N hδ) (G.stage_finite_sets hδ.le) names hnames
    (LargeSeed.first_PA beta hbeta hcof)
  have HN := G.ground_named_nno n z s hn hz hsucc hs
    (LargeSeed.numbers_transitive beta hbeta) names
    (by simp [names,withNNONames]) (by simp [names,withNNONames])
    (by simp [names,withNNONames])
  have hcount : ({x : G.Node | G.auxiliaryMembership 7 x (names 10)} : Set G.Node).Countable := by
    simpa only [names,withNNONames,ite_true] using
      G.label_fiber_countable n (LargeSeed.numbers_fiber_countable beta hbeta)
  obtain ⟨D, _⟩ := MeasurableHull.measurable_countable_diagram hδ U complete nonprincipal
    G.auxiliaryMembership G.indexNode G.indexNode_inj (fun _ => True.intro)
    (fun _ _ h => h) names
  exact D.hu_two_level Laws Arith HN hcount

/-- The sole additional hypothesis is the existence of a measurable cardinal. -/
theorem hu_two_level_from_measurable
    (H : MeasurableHull.MeasurableCardinalExists) : HUTwoLevelExists := by
  obtain ⟨δ, hδ, U, complete, nonprincipal⟩ := H
  exact hu_two_level_of_measurable_measure δ hδ U complete nonprincipal

theorem hu_feferman_from_measurable
    (H : MeasurableHull.MeasurableCardinalExists) : HUFefermanModelExists :=
  hu_feferman_of_two_level (hu_two_level_from_measurable H)

/-- The measurable route supports the existing sheafification theorem
on the very carrier that has the HU NNO. -/
theorem hu_sheaf_model_from_measurable (H : MeasurableHull.MeasurableCardinalExists) :
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
      Feferman.UnlimitedTheory m ∧ HUSetStructure m ∧
      ∀ S : Sheafification.HUSite m, Sheafification.HUSheafificationComplete S := by
  obtain ⟨A, hA, hC, m, T, C, N⟩ := hu_two_level_from_measurable H
  letI : Nonempty A := hA
  letI : Countable A := hC
  obtain ⟨B, hB, m', U, N'⟩ := unlimited_hu_of_twoLevelChoice T C N
  exact ⟨B, hB, m', U, hu_structure_of_unlimited U N',
    fun S => Sheafification.hu_sheafification_complete S⟩

end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.hu_feferman_from_measurable

#print axioms MLEST.HUInfinity.hu_sheaf_model_from_measurable
