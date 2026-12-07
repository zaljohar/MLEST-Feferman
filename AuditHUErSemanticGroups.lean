import MLEST.HUInfinity.ERFinal
import MLEST.Feferman.ReferenceConsistency

namespace MLEST.HUInfinity.HUERReview

open MLEST.Reference MLEST.Reference.FinalExpanded MLEST.CompositionArithmetic
open FirstOrder FirstOrder.Language
open MLEST.Feferman MLEST.Feferman.Operational MLEST.MRPPT

#eval IO.println "S1 Syntax and language fidelity"
#print axioms MLEST.HUInfinity.ER.CountableDiagram.query_eq_auxEval
#print axioms MLEST.HUInfinity.nnoLaw_low
#print axioms MLEST.HUInfinity.nnoLaw_correct
#print axioms MLEST.HUInfinity.FirstNNOSyntax.named_correct

#eval IO.println "S2 Definitions and theorem-statement fidelity"
example :
    ER.ERPartitionTheorem ↔
    ∀ (c : ER.Coloring ER.PartitionIndex) (n : Nat),
      ∃ a : Fin n → ER.PartitionIndex, StrictMono a ∧
        ∀ p q : Fin c.arity → Fin n, StrictMono p → StrictMono q →
          c.color (a ∘ p) = c.color (a ∘ q) :=
  Iff.rfl

example : HUTwoLevelExists ↔
    ∃ (A : Type) (_ : Nonempty A) (_ : Countable A) (m : Membership A),
      TwoLevelTheory m ∧ ChoiceAt m 2 ∧ HasHUNNO m :=
  Iff.rfl

example : HUFefermanModelExists ↔
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A), HUFefermanCandidate m :=
  Iff.rfl

example :
    ER.ERPartitionTheorem →
    ∃ (A : Type) (_ : Nonempty A) (_ : Countable A) (m : Membership A),
      TwoLevelTheory m ∧ ChoiceAt m 2 ∧ HasHUNNO m :=
  hu_two_level_from_ER

#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_hasCompositionTable
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_hasHUNNO

#eval IO.println "S3 Axiom and schema fidelity"
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_fixedComp
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_choice2
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_uc2
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_uniformity2
#print axioms MLEST.Feferman.strength_schema_fidelity

#eval IO.println "S4 Simultaneous model construction"
example (H : ER.ERPartitionTheorem) :
    ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
      FefermanSemanticCandidate m ∧ HasCompleteMRPPT m ∧ HUSetStructure m := by
  obtain ⟨A, hA, m, combined⟩ := hu_feferman_from_ER H
  exact ⟨A, hA, m, combined.feferman, combined.mrppt, combined.hu⟩

#print axioms MLEST.HUInfinity.exists_rank_array
#print axioms MLEST.HUInfinity.ER.CountableDiagram.hu_two_level
#print axioms MLEST.HUInfinity.hu_feferman_of_two_level

#eval IO.println "S5 Induction and arithmetic interpretations"
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_ind1
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_hasFirstPA
#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_hasZ2
#print axioms MLEST.HUInfinity.nno_of_first

#eval IO.println "S6 Dependency and assumption audit"
#print axioms MLEST.HUInfinity.ER.finiteER_of_singleER
#print axioms MLEST.HUInfinity.hu_two_level_from_ER
#print axioms MLEST.HUInfinity.hu_feferman_from_ER

#eval IO.println "S7 Soundness and final endpoint correspondence"
theorem reference_consistent_from_hu (H : ER.ERPartitionTheorem) :
    UnlimitedReferenceConsistent := by
  intro derivation
  obtain ⟨A, hA, m, combined⟩ := hu_feferman_from_ER H
  letI : Nonempty A := hA
  letI : L.Structure A := structureOf m
  have laws : UnlimitedTheory (membershipOf A) := by
    rw [membership_structure]
    exact combined.feferman.previous.previous.previous.unlimited
  have contradiction :=
    Logic.derives_sound (unlimited_reference_model laws) derivation
      (Empty.elim : Empty → A) (fun q hq => by simp at hq)
  exact Formula.realize_bot.mp contradiction

#print axioms MLEST.HUInfinity.HUERReview.reference_consistent_from_hu

#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_twoLevelTheory
#print axioms MLEST.Feferman.unlimited_reference_consistent

end MLEST.HUInfinity.HUERReview
