import MLEST.HUInfinity.EREndpointAssembly
import MLEST.HUInfinity.LargeAuxiliaryUniformity
import MLEST.HUInfinity.LargeArithmeticSeeds
import MLEST.HUInfinity.LargeArithmeticLaws
import MLEST.HUInfinity.ERBound


/- The reference statements use the frozen public predicates. Their expanded
meanings are independently checked in the semantic audit. The lower
construction is shared with the submission without importing ERFinal. -/
noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman Cardinal
private theorem referenceConstruction (δ : Cardinal.{0}) (hδ : aleph0 < δ)
    (H : ER.SingleER δ.ord.ToType) : HUTwoLevelExists := by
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
  obtain ⟨D⟩ := G.exists_ER_diagram H names
  exact D.hu_two_level Laws Arith HN hcount


theorem hu_two_level_from_ER (partition : ER.ERPartitionTheorem) :
    HUTwoLevelExists :=
  referenceConstruction ER.partitionCardinal ER.partitionCardinal_gt_aleph0 partition

theorem hu_feferman_from_ER (partition : ER.ERPartitionTheorem) :
    HUFefermanModelExists :=
  hu_feferman_of_two_level (hu_two_level_from_ER partition)

end MLEST.HUInfinity
