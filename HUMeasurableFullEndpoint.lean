import HUReplacementAssembly
import HUMeasurableEndpoint

noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic Cardinal Filter
open MeasurableCylinder (CompleteBelow)
open MeasurableHull ReplacementAssembly
open scoped Filter

theorem hu_two_level_with_replacement_of_measure (δ : Cardinal.{0}) (hδ : aleph0 < δ)
    (U : Ultrafilter δ.ord.ToType) (complete : CompleteBelow U δ)
    (nonprincipal : ∀ a : δ.ord.ToType, ∀ᶠ b in (↑U : Filter δ.ord.ToType), b ≠ a) :
    ∃ (A : Type) (_ : Nonempty A) (_ : Countable A) (m : Membership A),
      TwoLevelTheory m ∧ Feferman.ChoiceAt m 2 ∧ HasHUNNO m ∧ HUFullReplacement m := by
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
  obtain ⟨D, e, _, _, ec, _, sat, all⟩ := MeasurableHull.measurable_countable_diagram
    hδ U complete nonprincipal G.auxiliaryMembership G.indexNode G.indexNode_inj
    (fun _ => True.intro) (fun _ _ h => h) names
  letI : CylinderInput δ.ord.ToType :=
    ⟨U, MeasurableCylinder.measurable_ordinal_tails U hδ.le complete nonprincipal⟩
  letI : MLEST.Reference.L.Structure G.Node :=
    structureOf G.auxiliaryMembership
  have top : e (D.c 0) = G.upperPoint := ec 0
  have nno := D.frame_hasHUNNO HN Laws hcount
  have fullNonempty : ∃ x, G.fullStageHU x := by
    obtain ⟨a, z, s, ha, _⟩ := nno
    have hc := (D.frame_hu_iff_marked_formula Laws.readout (fun _ => a.val) 0 a.property).mp ha
    have h := (sat (ER.markedHUFormula (D.c 0) 0) a.val).mpr hc
    have mapped : mapFormula e (ER.markedHUFormula (D.c 0) 0) =
        ER.markedHUFormula G.upperPoint 0 := by
      rw [← top]
      rfl
    rw [mapped] at h
    exact ⟨e a.val, h⟩
  have closure := (G.measurable_array_fullHU_schemes hδ U complete nonprincipal).2
  have fullLaws := G.full_stage_marked_replacement_laws closure fullNonempty
  have valid (p : Formula Nat) (_ : p.belowLevel 2) : ∀ x,
      (mapFormula (fun _ : Unit => D.c 0) (markedReplacementLaw p)).sat (shiftMarked D.r D.j) x := by
    apply (all (mapFormula (fun _ : Unit => D.c 0) (markedReplacementLaw p))).mp
    rw [map_comp, show e ∘ (fun _ : Unit => D.c 0) = fun _ => G.upperPoint
      from funext (fun _ => top)]
    exact fullLaws p
  exact ⟨D.Upper, D.stage_nonempty Laws.readout 0, D.stage_countable 0,
    (D.frame Laws.readout).membership, D.frame_twoLevelTheory Laws Arith,
    D.frame_choice2 Laws, nno, D.hu_replacement_of_marked_laws Laws.readout nno valid⟩

/-- Full HU Separation and Replacement, the HU set structure, and left-exact
sheafification all hold on one UnlimitedTheory carrier. -/
theorem hu_sheaf_separation_replacement_from_measurable
    (H : MeasurableHull.MeasurableCardinalExists) :
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
      Feferman.UnlimitedTheory m ∧ HUSetStructure m ∧ HUFullSeparation m ∧ HUFullReplacement m ∧
        ∀ S : Sheafification.HUSite m, Sheafification.HUSheafificationComplete S := by
  obtain ⟨δ, hδ, U, complete, nonprincipal⟩ := H
  obtain ⟨A, hA, hC, m, T, C, N, R⟩ :=
    hu_two_level_with_replacement_of_measure δ hδ U complete nonprincipal
  letI : Nonempty A := hA
  letI : Countable A := hC
  obtain ⟨B, hB, m', theory, nno, replacement, separation⟩ :=
    unlimited_with_hu_replacement T C N R
  exact ⟨B, hB, m', theory, hu_structure_of_unlimited theory nno, separation, replacement,
    fun S => Sheafification.hu_sheafification_complete S⟩

end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.hu_two_level_with_replacement_of_measure
#print axioms MLEST.HUInfinity.hu_sheaf_separation_replacement_from_measurable
