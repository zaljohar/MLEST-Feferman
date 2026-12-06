import MLEST.Feferman.EffectiveAxioms
import Mathlib.Data.W.Basic

namespace MLEST.Reference.EffectiveClosure
open MLEST.CompositionArithmetic
open MLEST.Reference.FinalExpanded.Logic
open FirstOrder FirstOrder.Language

private abbrev Tree := WType (fun a : Nat × Nat × Nat => Fin a.2.2)
private def leaf (tag payload : Nat) : Tree := ⟨(tag,payload,0), Fin.elim0⟩
private def one (tag payload : Nat) (a : Tree) : Tree := ⟨(tag,payload,1), fun _ => a⟩
private def two (tag payload : Nat) (a b : Tree) : Tree := ⟨(tag,payload,2), ![a,b]⟩

private def encodeTerm : MLEST.Term Nat → Tree
  | .var n => leaf 0 n 
  | .par n => leaf 1 n 

private def decodeTerm : Tree → Option (MLEST.Term Nat)
  | .mk (0,n,0) _ => some (.var n)
  | .mk (1,n,0) _ => some (.par n)
  | _ => none

private theorem termRoundtrip (p : MLEST.Term Nat) : decodeTerm (encodeTerm p) = some p := by
  induction p <;> simp [encodeTerm, decodeTerm, leaf, one, two, *]

private instance : Encodable (MLEST.Term Nat) :=
  Encodable.ofLeftInjection encodeTerm decodeTerm termRoundtrip

private def encodeFormula : MLEST.Formula Nat → Tree
  | .eq a b => two 0 0 (encodeTerm a) (encodeTerm b)
  | .mem n a b => two 1 n (encodeTerm a) (encodeTerm b)
  | .neg a => one 2 0 (encodeFormula a)
  | .conj a b => two 3 0 (encodeFormula a) (encodeFormula b)
  | .disj a b => two 4 0 (encodeFormula a) (encodeFormula b)
  | .impl a b => two 5 0 (encodeFormula a) (encodeFormula b)
  | .iff a b => two 6 0 (encodeFormula a) (encodeFormula b)
  | .all n a => one 7 n (encodeFormula a)
  | .ex n a => one 8 n (encodeFormula a)

private def decodeFormula : Tree → Option (MLEST.Formula Nat)
  | .mk (0,0,2) f => (decodeTerm (f 0)).bind fun a => (decodeTerm (f 1)).bind fun b => some (.eq a b)
  | .mk (1,n,2) f => (decodeTerm (f 0)).bind fun a => (decodeTerm (f 1)).bind fun b => some (.mem n a b)
  | .mk (2,0,1) f => (decodeFormula (f 0)).bind fun a => some (.neg a)
  | .mk (3,0,2) f => (decodeFormula (f 0)).bind fun a => (decodeFormula (f 1)).bind fun b => some (.conj a b)
  | .mk (4,0,2) f => (decodeFormula (f 0)).bind fun a => (decodeFormula (f 1)).bind fun b => some (.disj a b)
  | .mk (5,0,2) f => (decodeFormula (f 0)).bind fun a => (decodeFormula (f 1)).bind fun b => some (.impl a b)
  | .mk (6,0,2) f => (decodeFormula (f 0)).bind fun a => (decodeFormula (f 1)).bind fun b => some (.iff a b)
  | .mk (7,n,1) f => (decodeFormula (f 0)).bind fun a => some (.all n a)
  | .mk (8,n,1) f => (decodeFormula (f 0)).bind fun a => some (.ex n a)
  | _ => none

private theorem formulaRoundtrip (p : MLEST.Formula Nat) : decodeFormula (encodeFormula p) = some p := by
  induction p <;> simp [encodeFormula, decodeFormula, leaf, one, two, termRoundtrip, *]

private instance : Encodable (MLEST.Formula Nat) :=
  Encodable.ofLeftInjection encodeFormula decodeFormula formulaRoundtrip

private def encodeArithTerm : ArithTerm → Tree
  | .var n => leaf 0 n 
  | .zero  => leaf 1 0 
  | .succ a => one 2 0 (encodeArithTerm a)
  | .add a b => two 3 0 (encodeArithTerm a) (encodeArithTerm b)
  | .mul a b => two 4 0 (encodeArithTerm a) (encodeArithTerm b)

private def decodeArithTerm : Tree → Option (ArithTerm)
  | .mk (0,n,0) _ => some (.var n)
  | .mk (1,0,0) _ => some (.zero )
  | .mk (2,0,1) f => (decodeArithTerm (f 0)).bind fun a => some (.succ a)
  | .mk (3,0,2) f => (decodeArithTerm (f 0)).bind fun a => (decodeArithTerm (f 1)).bind fun b => some (.add a b)
  | .mk (4,0,2) f => (decodeArithTerm (f 0)).bind fun a => (decodeArithTerm (f 1)).bind fun b => some (.mul a b)
  | _ => none

private theorem arithTermRoundtrip (p : ArithTerm) : decodeArithTerm (encodeArithTerm p) = some p := by
  induction p <;> simp [encodeArithTerm, decodeArithTerm, leaf, one, two, *]

private instance : Encodable (ArithTerm) :=
  Encodable.ofLeftInjection encodeArithTerm decodeArithTerm arithTermRoundtrip

private def encodeArithFormula : ArithFormula → Tree
  | .eq a b => two 0 0 (encodeArithTerm a) (encodeArithTerm b)
  | .mem a n => one 1 n (encodeArithTerm a)
  | .neg a => one 2 0 (encodeArithFormula a)
  | .conj a b => two 3 0 (encodeArithFormula a) (encodeArithFormula b)
  | .allNum n a => one 4 n (encodeArithFormula a)
  | .allSet n a => one 5 n (encodeArithFormula a)

private def decodeArithFormula : Tree → Option (ArithFormula)
  | .mk (0,0,2) f => (decodeArithTerm (f 0)).bind fun a => (decodeArithTerm (f 1)).bind fun b => some (.eq a b)
  | .mk (1,n,1) f => (decodeArithTerm (f 0)).bind fun a => some (.mem a n)
  | .mk (2,0,1) f => (decodeArithFormula (f 0)).bind fun a => some (.neg a)
  | .mk (3,0,2) f => (decodeArithFormula (f 0)).bind fun a => (decodeArithFormula (f 1)).bind fun b => some (.conj a b)
  | .mk (4,n,1) f => (decodeArithFormula (f 0)).bind fun a => some (.allNum n a)
  | .mk (5,n,1) f => (decodeArithFormula (f 0)).bind fun a => some (.allSet n a)
  | _ => none

private theorem arithFormulaRoundtrip (p : ArithFormula) : decodeArithFormula (encodeArithFormula p) = some p := by
  induction p <;> simp [encodeArithFormula, decodeArithFormula, leaf, one, two, arithTermRoundtrip, *]

private instance : Encodable (ArithFormula) :=
  Encodable.ofLeftInjection encodeArithFormula decodeArithFormula arithFormulaRoundtrip

private def encodeCode : Code Nat → Nat × List Nat
  | .ext a => (0,[Encodable.encode a])
  | .comp a b => (1,[Encodable.encode a, Encodable.encode b])
  | .uniform a b => (2,[Encodable.encode a, Encodable.encode b])
  | .uv a => (3,[Encodable.encode a])
  | .up a => (4,[Encodable.encode a])
  | .uc a => (5,[Encodable.encode a])
  | .ind a => (6,[Encodable.encode a])
  | .univ  => (7,[])
  | .finite a b => (8,[Encodable.encode a, Encodable.encode b])

private def decodeCode : Nat × List Nat → Option (Code Nat)
  | (0,[a]) => (Encodable.decode a).bind fun a => some (.ext a)
  | (1,[a, b]) => (Encodable.decode a).bind fun a => (Encodable.decode b).bind fun b => some (.comp a b)
  | (2,[a, b]) => (Encodable.decode a).bind fun a => (Encodable.decode b).bind fun b => some (.uniform a b)
  | (3,[a]) => (Encodable.decode a).bind fun a => some (.uv a)
  | (4,[a]) => (Encodable.decode a).bind fun a => some (.up a)
  | (5,[a]) => (Encodable.decode a).bind fun a => some (.uc a)
  | (6,[a]) => (Encodable.decode a).bind fun a => some (.ind a)
  | (7,[]) => some (.univ )
  | (8,[a, b]) => (Encodable.decode a).bind fun a => (Encodable.decode b).bind fun b => some (.finite a b)
  | _ => none

private theorem codeRoundtrip (w : Code Nat) : decodeCode (encodeCode w) = some w := by
  cases w <;> simp [encodeCode, decodeCode, Encodable.encodek]

private instance : Encodable (Code Nat) :=
  Encodable.ofLeftInjection encodeCode decodeCode codeRoundtrip

private def encodeNamed : NamedLaw → Nat × List Nat
  | .z2Graph  => (0,[])
  | .z2Base  => (1,[])
  | .z2Comp a => (2,[Encodable.encode a])
  | .z2Ind a => (3,[Encodable.encode a])
  | .powers  => (4,[])
  | .table  => (5,[])
  | .paOps  => (6,[])
  | .paBase  => (7,[])
  | .paInd a => (8,[Encodable.encode a])
  | .fixed a => (9,[Encodable.encode a])

private def decodeNamed : Nat × List Nat → Option (NamedLaw)
  | (0,[]) => some (.z2Graph )
  | (1,[]) => some (.z2Base )
  | (2,[a]) => (Encodable.decode a).bind fun a => some (.z2Comp a)
  | (3,[a]) => (Encodable.decode a).bind fun a => some (.z2Ind a)
  | (4,[]) => some (.powers )
  | (5,[]) => some (.table )
  | (6,[]) => some (.paOps )
  | (7,[]) => some (.paBase )
  | (8,[a]) => (Encodable.decode a).bind fun a => some (.paInd a)
  | (9,[a]) => (Encodable.decode a).bind fun a => some (.fixed a)
  | _ => none

private theorem namedRoundtrip (w : NamedLaw) : decodeNamed (encodeNamed w) = some w := by
  cases w <;> simp [encodeNamed, decodeNamed, Encodable.encodek]

private instance : Encodable (NamedLaw) :=
  Encodable.ofLeftInjection encodeNamed decodeNamed namedRoundtrip

private def encodeMlest : MlestWitness → Nat × List Nat
  | .base a => (0,[Encodable.encode a])
  | .finite a => (1,[Encodable.encode a])
  | .arithmetic a => (2,[Encodable.encode a])
  | .fixed a b => (3,[Encodable.encode a, Encodable.encode b])
  | .choice a => (4,[Encodable.encode a])

private def decodeMlest : Nat × List Nat → Option (MlestWitness)
  | (0,[a]) => (Encodable.decode a).bind fun a => some (.base a)
  | (1,[a]) => (Encodable.decode a).bind fun a => some (.finite a)
  | (2,[a]) => (Encodable.decode a).bind fun a => some (.arithmetic a)
  | (3,[a, b]) => (Encodable.decode a).bind fun a => (Encodable.decode b).bind fun b => some (.fixed a b)
  | (4,[a]) => (Encodable.decode a).bind fun a => some (.choice a)
  | _ => none

private theorem mlestRoundtrip (w : MlestWitness) : decodeMlest (encodeMlest w) = some w := by
  cases w <;> simp [encodeMlest, decodeMlest, Encodable.encodek]

private instance : Encodable (MlestWitness) :=
  Encodable.ofLeftInjection encodeMlest decodeMlest mlestRoundtrip

private def encodeZfc : ZfcWitness → Nat × List Nat
  | .fixed a => (0,[Encodable.encode a])
  | .separation a => (1,[Encodable.encode a])
  | .replacement a => (2,[Encodable.encode a])

private def decodeZfc : Nat × List Nat → Option (ZfcWitness)
  | (0,[a]) => (Encodable.decode a).bind fun a => some (.fixed a)
  | (1,[a]) => (Encodable.decode a).bind fun a => some (.separation a)
  | (2,[a]) => (Encodable.decode a).bind fun a => some (.replacement a)
  | _ => none

private theorem zfcRoundtrip (w : ZfcWitness) : decodeZfc (encodeZfc w) = some w := by
  cases w <;> simp [encodeZfc, decodeZfc, Encodable.encodek]

private instance : Encodable (ZfcWitness) :=
  Encodable.ofLeftInjection encodeZfc decodeZfc zfcRoundtrip

def mlestAxiomNumber? (n : Nat) : Option Nat :=
  (Encodable.decode n : Option MlestWitness).bind fun w =>
    if w.valid then some (formulaNumber w.sentence) else none

def zfcAxiomNumber? (n : Nat) : Option Nat :=
  (Encodable.decode n : Option ZfcWitness).bind fun w => w.sentence.map formulaNumber

theorem mlestAxiomNumber_iff (k : Nat) :
    (∃ n, mlestAxiomNumber? n = some k) ↔ IsAxiomNumber effectiveMlest k := by
  constructor
  · rintro ⟨n,h⟩
    unfold mlestAxiomNumber? at h
    cases he : (Encodable.decode n : Option MlestWitness) with
    | none => simp [he] at h
    | some w =>
      simp only [he, Option.bind_some] at h
      split at h
      · exact ⟨w.sentence,⟨w,by assumption,rfl⟩,Option.some.inj h⟩
      · contradiction
  · rintro ⟨s,⟨w,h,rfl⟩,rfl⟩
    exact ⟨Encodable.encode w,by simp [mlestAxiomNumber?,Encodable.encodek,h]⟩

theorem zfcAxiomNumber_iff (k : Nat) :
    (∃ n, zfcAxiomNumber? n = some k) ↔ IsAxiomNumber effectiveZfc k := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨w,_,hw⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,hs,rfl⟩ := Option.map_eq_some_iff.mp hw
    exact ⟨s,⟨w,hs⟩,rfl⟩
  · rintro ⟨s,⟨w,hw⟩,rfl⟩
    exact ⟨Encodable.encode w,by simp [zfcAxiomNumber?,Encodable.encodek,hw]⟩


def collectAxioms (generate : Nat → Option Nat) : List Nat → Option (List Nat)
  | [] => some []
  | w :: ws => do
    let n ← generate w
    let ns ← collectAxioms generate ws
    pure (n :: ns)

theorem collectAxioms_iff (generate : Nat → Option Nat) (numbers : List Nat) :
    (∃ witnesses, collectAxioms generate witnesses = some numbers) ↔
      ∀ n ∈ numbers, ∃ w, generate w = some n := by
  constructor
  · rintro ⟨ws,h⟩
    induction ws generalizing numbers with
    | nil => simp [collectAxioms] at h; subst numbers; simp
    | cons w ws ih =>
      obtain ⟨n,hn,rest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ns,hns,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨w,hn⟩
      · exact ih ns hns j hj
  · intro h
    induction numbers with
    | nil => exact ⟨[],rfl⟩
    | cons n ns ih =>
      obtain ⟨w,hw⟩ := h n (by simp)
      obtain ⟨ws,hws⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
      exact ⟨w::ws,by simp [collectAxioms,hw,hws]⟩

/-- Check a proof with an explicitly supplied list of numerical axiom
witnesses. All inputs are finite numerical data. -/
def verify (generate : Nat → Option Nat) (witnesses : List Nat) (fuel certificate conclusion : Nat) : Bool :=
  (collectAxioms generate witnesses).any fun numbers =>
    (readFormula Empty conclusion).any fun p =>
      check numbers.contains fuel Empty [] p certificate

theorem verify_iff_derives (generate : Nat → Option Nat) (T : L.Theory)
    (recognizes : ∀ k, (∃ n, generate n = some k) ↔ IsAxiomNumber T k) (p : L.Sentence) :
    (∃ ws fuel n, verify generate ws fuel n (formulaNumber p) = true) ↔
      MLEST.Reference.FinalExpanded.Logic.Derives T Empty [] p := by
  rw [← numericProof_iff]
  constructor
  · rintro ⟨ws,fuel,n,h⟩
    unfold verify at h
    cases he : collectAxioms generate ws with
    | none => simp [he] at h
    | some numbers =>
      refine ⟨numbers,fuel,n,?_,?_⟩
      · intro j hj
        exact (recognizes j).mp ((collectAxioms_iff _ _).mp ⟨ws,he⟩ j hj)
      · simpa only [he, Option.any_some] using h
  · rintro ⟨numbers,fuel,n,h,accept⟩
    obtain ⟨ws,hw⟩ := (collectAxioms_iff generate numbers).mpr (fun j hj => (recognizes j).mpr (h j hj))
    exact ⟨ws,fuel,n,by simp only [verify,hw,Option.any_some]; exact accept⟩

theorem verifyMlest_iff (p : L.Sentence) :
    (∃ ws fuel n, verify mlestAxiomNumber? ws fuel n (formulaNumber p) = true) ↔
      MLEST.Reference.FinalExpanded.Logic.Derives effectiveMlest Empty [] p :=
  verify_iff_derives _ _ mlestAxiomNumber_iff p

theorem verifyZfc_iff (p : L.Sentence) :
    (∃ ws fuel n, verify zfcAxiomNumber? ws fuel n (formulaNumber p) = true) ↔
      MLEST.Reference.FinalExpanded.Logic.Derives effectiveZfc Empty [] p :=
  verify_iff_derives _ _ zfcAxiomNumber_iff p

theorem effectiveMlest_consistent :
    ¬ ∃ ws fuel n, verify mlestAxiomNumber? ws fuel n (formulaNumber (⊥ : L.Sentence)) = true := by
  intro h
  have der := (verifyMlest_iff _).mp h
  obtain ⟨A,hA,m,H⟩ := MLEST.Feferman.unlimited_model_exists
  letI := hA
  letI := structureOf m
  have hm : MLEST.Feferman.UnlimitedTheory (membershipOf A) := by
    rw [membership_structure]
    exact H
  exact Formula.realize_bot.mp
    (MLEST.Reference.FinalExpanded.Logic.derives_sound (effectiveMlest_models.mpr (MLEST.Feferman.unlimited_reference_model hm)) der
      (Empty.elim : Empty → A) (fun _ h => False.elim (List.not_mem_nil h)))


open MLEST.Feferman

private theorem witnessList (T : List L.Sentence) (hT : ∀ s ∈ T, s ∈ effectiveMlest) :
    ∃ ws : List MlestWitness, (∀ w ∈ ws, w.valid = true) ∧ ws.map MlestWitness.sentence = T := by
  induction T with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons s ts ih =>
    obtain ⟨w,hw,eq⟩ := hT s (List.mem_cons_self ..)
    obtain ⟨ws,hws,he⟩ := ih (fun s hs => hT s (List.mem_cons_of_mem _ hs))
    refine ⟨w::ws,?_,by simp [eq,he]⟩
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact hw
    · exact hws w' hw'

theorem effective_fragment_depth (T : List L.Sentence) (hT : ∀ s ∈ T, s ∈ effectiveMlest) :
    ∃ k, ∀ d, 2 ≤ d → k ≤ d → ∀ S : StrengthenedStage d,
      letI := S.old.stage.inhabited
      letI := structureOf S.old.stage.m
      ∀ s ∈ T, S.old.stage.A ⊨ s := by
  obtain ⟨ws,hvalid,rfl⟩ := witnessList T hT
  let originals := ws.map MlestWitness.original
  have hOriginals : ∀ s ∈ originals, s ∈ unlimitedReferenceTheory := by
    intro s hs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact (mlestWitness_image _).mpr ⟨w,hvalid w hw,rfl⟩
  obtain ⟨k,hk⟩ := finite_fragment_depth originals hOriginals
  refine ⟨k,fun d hd hkd S s hs => ?_⟩
  letI := S.old.stage.inhabited
  letI := structureOf S.old.stage.m
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
  exact w.same_models.mpr (hk d hd hkd S w.original (List.mem_map.mpr ⟨w,hw,rfl⟩))

end MLEST.Reference.EffectiveClosure
