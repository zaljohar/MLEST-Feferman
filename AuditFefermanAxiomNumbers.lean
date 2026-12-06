import MLEST.Feferman.AxiomNumbers

open FirstOrder FirstOrder.Language
open MLEST.Reference MLEST.Reference.EffectiveClosure
open MLEST.Reference.FinalExpanded.Logic

#print axioms translateCode_eq
#print axioms closeCode_same_models
#print axioms effectiveZfc_models
#print axioms effectiveMlest_models
#print axioms zfcAxiomNumber_iff
#print axioms mlestAxiomNumber_iff
#print axioms verifyZfc_iff
#print axioms verifyMlest_iff
#print axioms effectiveMlest_consistent
#print axioms effective_fragment_depth

private def rejectedFixed := Encodable.encode ((0 : Nat), ([8] : List Nat))
private def rejectedChoice := Encodable.encode ((4 : Nat), ([1] : List Nat))

#eval (zfcAxiomNumber? rejectedFixed).isNone
#eval (mlestAxiomNumber? rejectedChoice).isNone
#eval (collectAxioms zfcAxiomNumber? [rejectedFixed]).isNone
