import MLEST.Feferman.AxiomNumbers
import MLEST.Feferman.BitFramesPrimrec

open FirstOrder FirstOrder.Language
open MLEST.Reference MLEST.Reference.EffectiveClosure
open MLEST.Reference.FinalExpanded.Logic
open MLEST.Feferman.BitFrames (encode_length decode_encode primEncode)

#print axioms decode_encode
#print axioms encode_length
#print axioms primEncode
#print axioms MLEST.Feferman.BitFrames.primDecode
#print axioms proofNode_primrec
#print axioms readProofNode_primrec
#print axioms readFormula_number
#print axioms readProofNode_node
#print axioms verifyZfc_iff
#print axioms verifyMlest_iff
#print axioms effective_fragment_depth

private def extWitness := Encodable.encode ((0 : Nat), ([0] : List Nat))
#eval (zfcAxiomNumber? extWitness).map (fun n => n.log2 + 1)
#eval do
  let k ← zfcAxiomNumber? extWitness
  let s ← readFormula Empty k
  pure (verify zfcAxiomNumber? [extWitness] 1 (proofNode 1 [k])
    (formulaNumber (s.relabel Empty.elim : L.Sentence)))
