import MLEST.Feferman.Operational.RemainingObligations
import MLEST.Feferman.Operational.AlgebraicRelationSemantics
import MLEST.MRPPT.Complete
import MLEST.FinalExpandedSoundness

namespace MLEST.Feferman.Operational.SemanticAudit

open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
open AlgebraicTranslation

variable {A : Type} {m : Membership A}

#eval IO.println "1 Syntax and language fidelity"
example (X R : Term A) (env : Nat → Term A) (n : Nat) (p : AlgFormula A)
    (hx : Before n X) (hr : Before n R) (h : ∀ i, Before n (env i)) (e : Nat → A) :
    (ordinaryCompile X R env n p).belowLevel 3 ∧
    ((ordinaryCompile X R env n p).eval m e ↔
      p.realize m (X.eval e) (R.eval e) (fun i => (env i).eval e)) :=
  ⟨ordinaryCompile_below X R env n p, ordinaryCompile_correct X R env n p hx hr h e⟩
#print axioms MLEST.Feferman.Operational.AlgebraicTranslation.closed_sentence_iff
#print axioms MLEST.Feferman.Operational.AlgebraicTranslation.term_total_unique
#print axioms MLEST.Feferman.Operational.AlgebraicTranslation.relation_realize_iff_exact_tuple

#eval IO.println "2 Definitions and theorem-statement fidelity"
example (U : GraphModel m) (C : CatFields A) (laws : CatLaws m C)
    (t base : Nat) (R : A) (h : 2 ≤ base) :
    SmallDiagramCocomplete m C t R base → SmallCommaCocomplete m C t R base :=
  small_diagram_to_small_comma U laws h
#print axioms MLEST.Feferman.Operational.comma_category
#print axioms MLEST.Feferman.Operational.diagram_colimit_to_comma
#print axioms MLEST.Feferman.Operational.comma_colimit_to_diagram
#print axioms MLEST.Feferman.Operational.general_small_limits_to_freyd
#print axioms MLEST.Feferman.Operational.has_raised_set_operations
#print axioms MLEST.Feferman.Operational.has_represented_yoneda
#print axioms MLEST.Feferman.Operational.kan_pre_direct
#print axioms MLEST.Feferman.Operational.kan_post_direct

#eval IO.println "3 Axiom and schema fidelity"
#print axioms MLEST.Feferman.strength_schema_fidelity
#print axioms MLEST.Feferman.unlimited_reference_model

#eval IO.println "4 Simultaneous model construction"
example : ∃ (A : Type) (_ : Nonempty A) (m : Membership A),
    ExpandedTheory m ∧ FCC m ∧ RC m :=
  unlimited_model_exists
#print axioms MLEST.Feferman.two_level_exists_with_choice
#print axioms MLEST.Feferman.advance_strengthened
#print axioms MLEST.Feferman.strengthened_limit

#eval IO.println "5 Induction and arithmetic interpretations"
#print axioms MLEST.Reference.FinalExpanded.expanded_reference_consistent
#print axioms MLEST.MRPPT.complete_mrppt_of_expanded
#print axioms MLEST.Feferman.unlimited_of_twoLevelChoice
#print axioms MLEST.Feferman.frame_choice2
example (H : FefermanSemanticCandidate m) : HasFirstPA m ∧ HasZ2 m := by
  have base : ExpandedTheory m := H.previous.previous.previous.unlimited.1
  exact base.2.2.2.2.2

#eval IO.println "6 Dependency and assumption audit"
#print axioms MLEST.Feferman.Operational.has_size_based_left_kan
#print axioms MLEST.Feferman.Operational.small_diagram_right_colimit_tail
#print axioms MLEST.Feferman.Operational.general_continuity_to_equalizers
#print axioms MLEST.Feferman.Operational.general_continuity_to_products

#eval IO.println "7 Soundness and final endpoint correspondence"
#print axioms MLEST.Feferman.Operational.diagonal_boundary
#print axioms MLEST.Feferman.unlimited_reference_consistent
#print axioms MLEST.Feferman.Operational.feferman_semantic_candidate_and_consistency

end MLEST.Feferman.Operational.SemanticAudit
