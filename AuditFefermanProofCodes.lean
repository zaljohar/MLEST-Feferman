import MLEST.Feferman.ProofCodes

open FirstOrder FirstOrder.Language
open MLEST.Reference MLEST.Reference.FinalExpanded.Logic

#print axioms readFormula_number
#print axioms quantifyOne_eq
#print axioms check_sound
#print axioms check_iff_derivable
#print axioms numericProof_iff
#print axioms zfc_consistency_numeric
#print axioms unlimited_consistency_numeric
#print axioms zfc_consistent_iff_no_checked_proof
#print axioms unlimited_consistent_iff_no_checked_proof
#print axioms unlimited_no_checked_contradiction

private def equality : L.Formula (Empty ⊕ Unit) := atomEq (.inr ()) (.inr ())
private def equalityCode : Nat :=
  proofNode 6 [formulaNumber equality, proofNode 9 [Encodable.encode (.inr () : Empty ⊕ Unit)] ]

#eval check (fun _ => false) 2 Empty [] (quantifyOne equality) equalityCode
#eval check (fun _ => false) 1 Empty [] (quantifyOne equality) equalityCode
#eval check (fun _ => false) 2 Empty [] ⊥ equalityCode
