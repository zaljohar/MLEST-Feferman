import MLEST.Feferman.Operational.AlgebraicClosedFormulas
import MLEST.Feferman.ReferenceConsistency

/-! Reference for the submitted consolidated candidate. This module
does not import RemainingObligations. Each additional field is specified
in terms of the lower-level diagram and formula languages and proved
from those modules. The full ZFC-relative endpoint is outside this fixture. -/
namespace MLEST.Feferman.Operational
open MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat MLEST.MRPPT
open AlgebraicTranslation

def HasGenuineSmallFreydBridge {A : Type} (m : Membership A) : Prop :=
  ∀ (D C : CatFields A) (F : FunFields A) (i : Nat) (reservoir : A),
    CatLaws m D → CatLaws m C → FunOn m D C F → ParallelShapeSmall m i reservoir →
    GenuineSmallComplete m D i reservoir → GenuineSmallContinuous m D C F i reservoir →
    LocallyIndexSmall m D i reservoir →
    (∀ c, Ob m C c → ∃ k s, 2 ≤ k ∧ SolutionAt m D C F k c s ∧ IndexSmall m k s i reservoir) →
    SmallFreydHypotheses m D C F i reservoir

def HasOrdinaryAlgebraicSemantics {A : Type} (m : Membership A) : Prop :=
  (∀ s o X G, MixedSignature m s o → MixedValid m s o X G →
    ∀ v : Nat → A, (∀ i, m 2 (v i) X) → ∀ t : AlgTerm A, TermWellFormed m s o t →
    ∃ x, m 2 x X ∧ termValue m G v t x ∧ (∀ y, termValue m G v t y → y=x)) ∧
  (∀ X G : Term A, ∀ env : Nat → Term A, ∀ bound (sentence : AlgFormula A),
    Before bound X → Before bound G → (∀ i, Before bound (env i)) → ∀ v : Nat → A,
      (ordinaryCompile X G env bound sentence).belowLevel 3 ∧
      ((ordinaryCompile X G env bound sentence).eval m v ↔
        sentence.realize m (X.eval v) (G.eval v) (fun i => (env i).eval v)))

def HasClosedAlgebraicModels {A : Type} (m : Membership A) : Prop :=
  ∀ s o, MixedSignature m s o →
  ∀ sentence : AlgFormula A, sentence.free = [] → FormulaWellFormed m s o sentence →
  ∃ label fields, CatRecord (gradeView m 1) label fields ∧ CatLaws (gradeView m 1) fields ∧
    Rep m 3 fields.objects (fun x => MixedObject m s o x ∧
      ∃ X G, Pair1 m X G x ∧ SentenceHolds m X G sentence) ∧
    (∀ x y f, Hom (gradeView m 1) fields x y f ↔ MixedMor m s o x y f ∧
      (∃ X G, Pair1 m X G x ∧ SentenceHolds m X G sentence) ∧
      (∃ X G, Pair1 m X G y ∧ SentenceHolds m X G sentence))

structure FefermanSemanticCandidate {A : Type} (m : Membership A) : Prop where
  previous : FefermanDiagramCandidate m
  generalFreyd : ∀ i, HasGenuineSmallFreydBridge (gradeView m i)
  ordinaryAlgebraic : ∀ i, HasOrdinaryAlgebraicSemantics (gradeView m i)
  closedModelCats : ∀ i, HasClosedAlgebraicModels (gradeView m i)

theorem feferman_semantic_candidate_and_consistency :
    (∃ (Carrier : Type) (_ : Nonempty Carrier) (m : Membership Carrier),
      FefermanSemanticCandidate m) ∧ UnlimitedReferenceConsistent := by
  refine ⟨?_, unlimited_reference_consistent⟩
  obtain ⟨Carrier, nonempty, m, earlier⟩ := feferman_diagram_candidate_model_exists
  letI : Nonempty Carrier := nonempty
  have G (i : Nat) : GraphModel (gradeView m i) :=
    grade_view_model (of_unlimited earlier.previous.previous.unlimited) i
  refine ⟨Carrier, nonempty, m, earlier, ?_, ?_, ?_⟩
  · intro i D C F t reservoir LD LC HF capacity limits continuous locallySmall solutions
    exact general_small_limits_to_freyd (G i) LD LC HF capacity limits continuous locallySmall solutions
  · intro i
    constructor
    · intro s o X R signature model v hv term wf
      exact term_total_unique (G i) signature model v hv term wf
    · intro X R env n p hX hR hEnv v
      exact ⟨ordinaryCompile_below X R env n p,
        ordinaryCompile_correct X R env n p hX hR hEnv v⟩
  · intro i s o signature p closed wf
    exact closed_algebraic_models (G i) signature p closed wf

end MLEST.Feferman.Operational
