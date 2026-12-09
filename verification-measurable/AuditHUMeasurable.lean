import HUMeasurableFullEndpoint
import MLEST.Feferman.ReferenceConsistency

namespace MLEST.HUInfinity.MeasurableReview
open MLEST.Reference MLEST.Reference.FinalExpanded MLEST.CompositionArithmetic
open MLEST.Feferman MLEST.HUInfinity.ReplacementSyntax
open FirstOrder FirstOrder.Language
open Filter
open scoped Filter

#eval IO.println "S1 Syntax and language fidelity"
example (p : MLEST.Formula Nat) (low : p.belowLevel 2) :
    (openReplacement p).belowLevel 2 := openReplacement_low p low
#print axioms MLEST.HUInfinity.ReplacementSyntax.guardedClosure_iff
#print axioms MLEST.HUInfinity.ER.CountableDiagram.markedStageHUFormula_eval

#eval IO.println "S2 Definitions and theorem-statement fidelity"
example : MeasurableHull.MeasurableCardinalExists ↔
    ∃ δ : Cardinal.{0}, Cardinal.aleph0 < δ ∧
      ∃ U : Ultrafilter δ.ord.ToType, MeasurableCylinder.CompleteBelow U δ ∧
        ∀ a : δ.ord.ToType, ∀ᶠ b in (↑U : Filter δ.ord.ToType), b ≠ a := Iff.rfl
example {A : Type} (m : Membership A) : HUFullReplacement m ↔
    ∀ (X : HUObject m) (p : MLEST.Formula (HUObject m)), p.belowLevel 2 →
      (∀ x : HUObject m, m 2 x.val X.val →
        ∃! y, p.eval (internalHUMembership m) (put (fun _ => y) 0 x)) →
      ∃ Y : HUObject m, ∀ y : HUObject m, m 2 y.val Y.val ↔
        ∃ x : HUObject m, m 2 x.val X.val ∧
          p.eval (internalHUMembership m) (put (fun _ => y) 0 x) := Iff.rfl
example {A : Type} (m : Membership A) : HUFullSeparation m ↔
    ∀ (X : HUObject m) (p : MLEST.Formula (HUObject m)), p.belowLevel 2 →
      ∃ Y : HUObject m, ∀ x : HUObject m,
        m 2 x.val Y.val ↔ m 2 x.val X.val ∧ p.sat (internalHUMembership m) x := Iff.rfl

#eval IO.println "S3 Axiom and schema fidelity"
#print axioms MLEST.HUInfinity.MeasurableCylinder.regular_of_measure
#print axioms MLEST.HUInfinity.LargeArrayData.measurable_array_fullHU_schemes
#print axioms MLEST.Reference.CountableShiftReduction.marked_schema_iff
#print axioms MLEST.HUInfinity.ReplacementAssembly.replacementLaws_low
#print axioms MLEST.HUInfinity.ReplacementAssembly.unlimited_with_hu_replacement

#eval IO.println "S4 Simultaneous model construction"
example (H : MeasurableHull.MeasurableCardinalExists) :
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
      UnlimitedTheory m ∧ HUSetStructure m ∧ HUFullSeparation m ∧ HUFullReplacement m ∧
        ∀ S : Sheafification.HUSite m, Sheafification.HUSheafificationComplete S :=
  hu_sheaf_separation_replacement_from_measurable H
#print axioms MLEST.HUInfinity.MeasurableHull.measurable_countable_diagram

#eval IO.println "S5 Induction and arithmetic interpretations"
example (H : MeasurableHull.MeasurableCardinalExists) :
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
      IndL1 m ∧ HasFirstPA m ∧ HasZ2 m ∧ HasHUNNO m ∧ HUFullReplacement m := by
  obtain ⟨A, hA, m, U, hu, _, R, _⟩ := hu_sheaf_separation_replacement_from_measurable H
  exact ⟨A, hA, m, U.1.1.induction, U.1.2.2.2.2.2.1, U.1.2.2.2.2.2.2, hu.nno, R⟩
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_hasHUNNO

#eval IO.println "S6 Dependency and assumption audit"
#print axioms MLEST.HUInfinity.hu_two_level_with_replacement_of_measure
#print axioms MLEST.HUInfinity.hu_sheaf_separation_replacement_from_measurable

#eval IO.println "S7 Soundness and final endpoint correspondence"
theorem reference_consistent_from_measurable (H : MeasurableHull.MeasurableCardinalExists) :
    UnlimitedReferenceConsistent := by
  intro derivation
  obtain ⟨A, hA, m, theory, _⟩ := hu_sheaf_separation_replacement_from_measurable H
  letI : Nonempty A := hA
  letI : L.Structure A := structureOf m
  have laws : UnlimitedTheory (membershipOf A) := by
    rwa [membership_structure]
  have contradiction :=
    Logic.derives_sound (unlimited_reference_model laws) derivation
      (Empty.elim : Empty → A) (fun q hq => by simp at hq)
  exact FirstOrder.Language.Formula.realize_bot.mp contradiction
#print axioms MLEST.HUInfinity.MeasurableReview.reference_consistent_from_measurable

end MLEST.HUInfinity.MeasurableReview
