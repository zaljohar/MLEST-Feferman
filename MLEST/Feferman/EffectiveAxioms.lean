import MLEST.Feferman.EffectiveClosure

namespace MLEST.Reference.EffectiveClosure
open FirstOrder FirstOrder.Language
open MLEST.Reference.FinalExpanded
open MLEST.Reference.FinalExpanded.Logic
open MLEST.Feferman MLEST.Feferman.ZFCReference

private def allNamed {P : Type} [DecidableEq P] (i : Nat) (p : F P) : F P :=
  quantifyOne (p.relabel (fun j => if j = v i then Sum.inr () else Sum.inl j))

private def exNamed {P : Type} [DecidableEq P] (i : Nat) (p : F P) : F P :=
  existOne (p.relabel (fun j => if j = v i then Sum.inr () else Sum.inl j))

private theorem allNamed_eq {P : Type} [DecidableEq P] (i : Nat) (p : F P) :
    allNamed i p = aQ i p := by
  simp only [allNamed, quantifyOne_eq, aQ, allF]
  congr 2
  funext j
  split <;> simp_all

private theorem exNamed_eq {P : Type} [DecidableEq P] (i : Nat) (p : F P) :
    exNamed i p = eQ i p := by
  simp only [exNamed, existOne_eq, eQ, exF]
  congr 2
  funext j
  split <;> simp_all

private def uniformFCode {P : Type} [DecidableEq P] (n : Nat) (x : P ⊕ Nat) : F P :=
  allNamed 20 ((atomMem (n-1) (v 20) x).iff (atomMem n (v 20) x))

private def subFCode {P : Type} [DecidableEq P] (n a b : Nat) : F P :=
  allNamed 21 ((memV n 21 a).imp (memV n 21 b))

private def zeroFCode {P : Type} [DecidableEq P] (a : Nat) : F P := allNamed 22 (memV 1 22 a).not
private def succFCode {P : Type} [DecidableEq P] (a b : Nat) : F P :=
  allNamed 22 ((memV 1 22 b).iff (memV 1 22 a ⊔ eqV 22 a))
private def transFCode {P : Type} [DecidableEq P] (a : Nat) : F P :=
  allNamed 23 (allNamed 24 ((memV 1 23 24).imp ((memV 1 24 a).imp (memV 1 23 a))))

private def ordFCode {P : Type} [DecidableEq P] (a : Nat) : F P :=
  transFCode a ⊓
  allNamed 10 ((memV 1 10 a).imp (transFCode 10)) ⊓
  allNamed 10 ((memV 1 10 a).imp (memV 1 10 10).not) ⊓
  allNamed 10 (allNamed 11 ((memV 1 10 a).imp ((memV 1 11 a).imp
    (eqV 10 11 ⊔ memV 1 10 11 ⊔ memV 1 11 10)))) ⊓
  allNamed 12 ((subFCode 1 12 a).imp ((exNamed 13 (memV 1 13 12)).imp
    (exNamed 13 (memV 1 13 12 ⊓ allNamed 14 ((memV 1 14 12).imp (memV 1 14 13).not)))))

private def natFCode {P : Type} [DecidableEq P] (a : Nat) : F P :=
  ordFCode a ⊓ (zeroFCode a ⊔ exNamed 15 (succFCode 15 a)) ⊓
    allNamed 16 ((memV 1 16 a).imp (zeroFCode 16 ⊔ exNamed 15 (succFCode 15 16)))

private def goodFCode {P : Type} [DecidableEq P] (n : Nat) : MLEST.Formula P → F P
  | .eq a b | .mem _ a b => goodTerm a ⊓ goodTerm b
  | .neg p | .all _ p | .ex _ p => goodFCode n p
  | .conj p q | .disj p q | .impl p q | .iff p q => goodFCode n p ⊓ goodFCode n q
where
  goodTerm : MLEST.Term P → F P
    | .var _ => ⊤
    | .par a => uniformFCode n (prm a)

private def extFCode {P : Type} [DecidableEq P] (n : Nat) : F P :=
  allNamed 0 (allNamed 1 ((allNamed 2 ((memV n 2 0).iff (memV n 2 1))).imp (eqV 0 1)))
private def compFCode {P : Type} [DecidableEq P] (n : Nat) (p : MLEST.Formula P) : F P :=
  exNamed 1 (allNamed 0 ((memV n 0 1).iff (unaryCode p 0)))
private def protectedFCode {P : Type} [DecidableEq P] (n : Nat) (p : MLEST.Formula P) : F P :=
  (goodFCode n p).imp (allNamed 1 ((allNamed 0 ((memV n 0 1).iff (unaryCode p 0))).imp
    ((memV n 1 1).not.imp (uniformFCode n (v 1)))))
private def uvFCode {P : Type} [DecidableEq P] (n : Nat) : F P :=
  exNamed 0 (allNamed 1 (memV (n-1) 1 0) ⊓ uniformFCode n (v 0))
private def upFCode {P : Type} [DecidableEq P] (n : Nat) : F P :=
  allNamed 0 ((uniformFCode n (v 0)).imp (exNamed 1
    (allNamed 2 ((memV (n-1) 2 1).iff (subFCode (n-1) 2 0)) ⊓ uniformFCode n (v 1))))
private def ucFCode {P : Type} [DecidableEq P] (n : Nat) : F P :=
  allNamed 0 ((allNamed 1 ((memV n 1 0).imp (uniformFCode n (v 1)))).imp (uniformFCode n (v 0)))
private def indFCode {P : Type} [DecidableEq P] (p : MLEST.Formula P) : F P :=
  allNamed 1 ((zeroFCode 1).imp ((unaryCode p 1).imp
    ((allNamed 2 (allNamed 3 ((natFCode 2).imp ((succFCode 2 3).imp ((unaryCode p 2).imp (unaryCode p 3)))))).imp
      (allNamed 4 ((natFCode 4).imp (unaryCode p 4))))))
private def univFCode {P : Type} [DecidableEq P] : F P := exNamed 0 (allNamed 1 (memV 1 1 0))
private def listFCode {P : Type} [DecidableEq P] (l : List P) (i : Nat) : F P :=
  match l with
  | [] => ⊥
  | a::l => atomEq (v i) (prm a) ⊔ listFCode l i
private def finiteFCode {P : Type} [DecidableEq P] (n : Nat) (l : List P) : F P :=
  exNamed 1 (allNamed 0 ((memV n 0 1).iff (listFCode l 0)))

private theorem uniformFCode_eq {P : Type} [DecidableEq P] (n : Nat) (x : P ⊕ Nat)  :
    uniformFCode (P := P) n x = uniformF n x := by
  simp [uniformFCode, uniformF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem subFCode_eq {P : Type} [DecidableEq P] (n a b : Nat)  :
    subFCode (P := P) n a b = subF n a b := by
  simp [subFCode, subF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem zeroFCode_eq {P : Type} [DecidableEq P] (a : Nat)  :
    zeroFCode (P := P) a = zeroF a := by
  simp [zeroFCode, zeroF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem succFCode_eq {P : Type} [DecidableEq P] (a b : Nat)  :
    succFCode (P := P) a b = succF a b := by
  simp [succFCode, succF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem transFCode_eq {P : Type} [DecidableEq P] (a : Nat)  :
    transFCode (P := P) a = transF a := by
  simp [transFCode, transF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem ordFCode_eq {P : Type} [DecidableEq P] (a : Nat)  :
    ordFCode (P := P) a = ordF a := by
  simp [ordFCode, ordF, allNamed_eq, exNamed_eq, unaryCode_eq, subFCode_eq, transFCode_eq]

private theorem natFCode_eq {P : Type} [DecidableEq P] (a : Nat)  :
    natFCode (P := P) a = natF a := by
  simp [natFCode, natF, allNamed_eq, exNamed_eq, unaryCode_eq, zeroFCode_eq, succFCode_eq, ordFCode_eq]

private theorem extFCode_eq {P : Type} [DecidableEq P] (n : Nat)  :
    extFCode (P := P) n = extF n := by
  simp [extFCode, extF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem compFCode_eq {P : Type} [DecidableEq P] (n : Nat) (p : MLEST.Formula P)  :
    compFCode (P := P) n p = compF n p := by
  simp [compFCode, compF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem protectedFCode_eq {P : Type} [DecidableEq P] (n : Nat) (p : MLEST.Formula P)  :
    protectedFCode (P := P) n p = protectedF n p := by
  have good : ∀ q : MLEST.Formula P, goodFCode n q = goodF n q := by
    intro q
    have term (t : MLEST.Term P) : goodFCode.goodTerm n t = goodF.goodTerm n t := by
      cases t <;> simp [goodFCode.goodTerm, goodF.goodTerm, uniformFCode_eq]
    induction q <;> simp [goodFCode, goodF, term, *]
  simp [protectedFCode, protectedF, allNamed_eq, exNamed_eq, unaryCode_eq, uniformFCode_eq, good]

private theorem uvFCode_eq {P : Type} [DecidableEq P] (n : Nat)  :
    uvFCode (P := P) n = uvF n := by
  simp [uvFCode, uvF, allNamed_eq, exNamed_eq, unaryCode_eq, uniformFCode_eq]

private theorem upFCode_eq {P : Type} [DecidableEq P] (n : Nat)  :
    upFCode (P := P) n = upF n := by
  simp [upFCode, upF, allNamed_eq, exNamed_eq, unaryCode_eq, uniformFCode_eq, subFCode_eq]

private theorem ucFCode_eq {P : Type} [DecidableEq P] (n : Nat)  :
    ucFCode (P := P) n = ucF n := by
  simp [ucFCode, ucF, allNamed_eq, exNamed_eq, unaryCode_eq, uniformFCode_eq]

private theorem indFCode_eq {P : Type} [DecidableEq P] (p : MLEST.Formula P)  :
    indFCode (P := P) p = indF p := by
  simp [indFCode, indF, allNamed_eq, exNamed_eq, unaryCode_eq, zeroFCode_eq, succFCode_eq, natFCode_eq]

private theorem univFCode_eq {P : Type} [DecidableEq P]  :
    univFCode (P := P)  = univF  := by
  simp [univFCode, univF, allNamed_eq, exNamed_eq, unaryCode_eq]

private theorem finiteFCode_eq {P : Type} [DecidableEq P] (n : Nat) (l : List P)  :
    finiteFCode (P := P) n l = finiteF n l := by
  have list (l : List P) (i : Nat) : listFCode l i = listF l i := by
    induction l <;> simp [listFCode, listF, *]
  simp [finiteFCode, finiteF, allNamed_eq, exNamed_eq, unaryCode_eq, list]

def codeFormula (c : Code Nat) : F Nat :=
  match c with
  | .ext n => extFCode n
  | .comp n p => compFCode n p
  | .uniform n p => protectedFCode n p
  | .uv n => uvFCode n
  | .up n => upFCode n
  | .uc n => ucFCode n
  | .ind p => indFCode p
  | .univ => univFCode
  | .finite n l => finiteFCode n l

theorem codeFormula_eq (c : Code Nat) : codeFormula c = c.formula := by
  cases c <;> simp [codeFormula, Code.formula, extFCode_eq, compFCode_eq,
    protectedFCode_eq, uvFCode_eq, upFCode_eq, ucFCode_eq, indFCode_eq,
    univFCode_eq, finiteFCode_eq]


theorem closeCode_same_models {A α : Type} [Nonempty A] [L.Structure A]
    [Encodable α] [DecidableEq α] (p : L.Formula α) :
    (A ⊨ closeCode p) ↔ A ⊨ closeF p :=
  (closeCode_realize p).trans (closeF_realize p).symm

theorem exCloseCode_same_models {A α : Type} [Nonempty A] [L.Structure A]
    [Encodable α] [DecidableEq α] (p : L.Formula α) :
    (A ⊨ exCloseCode p) ↔ A ⊨ p.exClosure :=
  (exCloseCode_realize p).trans (realize_exclosure p).symm

def belowTest {P : Type} (k : Nat) : MLEST.Formula P → Bool
  | .eq _ _ => true
  | .mem n _ _ => decide (1 ≤ n ∧ n < k)
  | .neg p | .all _ p | .ex _ p => belowTest k p
  | .conj p q | .disj p q | .impl p q | .iff p q => belowTest k p && belowTest k q

theorem belowTest_correct {P : Type} (k : Nat) (p : MLEST.Formula P) :
    belowTest k p = true ↔ p.belowLevel k := by
  induction p <;> simp [belowTest, MLEST.Formula.belowLevel, *]

def fixedTest {P : Type} (k : Nat) : MLEST.Formula P → Bool
  | .eq _ _ => true
  | .mem n _ t => decide (1 ≤ n) && (decide (n < k) ||
      (decide (n = k) && match t with | .par _ => true | .var _ => false))
  | .neg p | .all _ p | .ex _ p => fixedTest k p
  | .conj p q | .disj p q | .impl p q | .iff p q => fixedTest k p && fixedTest k q

theorem fixedTest_correct {P : Type} (k : Nat) (p : MLEST.Formula P) :
    fixedTest k p = true ↔ FixedAt k p := by
  induction p with
  | mem n a t => cases t <;> simp [fixedTest, FixedAt, Literal]
  | _ => simp [fixedTest, FixedAt, *]

def targetTest : Code Nat → Bool
  | .ext n => decide (1 ≤ n)
  | .comp n p | .uniform n p => decide (2 ≤ n) && belowTest n p
  | .uv n | .up n | .uc n => decide (2 ≤ n)
  | .ind p => belowTest 2 p
  | .univ | .finite _ _ => false

theorem targetTest_correct (c : Code Nat) : targetTest c = true ↔ c.target := by
  cases c <;> simp [targetTest, Code.target, belowTest_correct]


open MLEST.CompositionArithmetic
open MLEST.Reference.FinalArithmetic (Names firstSig secondSig nativeGraph firstOpsLaw)
open MLEST.CompositionArithmetic.ArithmeticRelational (indQ)
open MLEST.Reference.ArithmeticReservoir (compQ)

inductive NamedLaw where
  | z2Graph | z2Base | z2Comp (q : ArithFormula) | z2Ind (q : ArithFormula)
  | powers | table | paOps | paBase | paInd (q : ArithFormula)
  | fixed (q : MLEST.Formula Nat)

private def plain : MLEST.Formula Empty → MLEST.Formula Names :=
  mapFormula Empty.elim

def NamedLaw.formula : NamedLaw → MLEST.Formula Names
  | .z2Graph => nativeGraph ArithmeticGraphLaws.law
  | .z2Base => FinalArithmetic.sentence secondSig StageArithmetic.baseQ
  | .z2Comp q => FinalArithmetic.sentence secondSig (compQ q)
  | .z2Ind q => FinalArithmetic.sentence secondSig (indQ q)
  | .powers => plain (firstPowersLaw Empty)
  | .table => plain tableLaw
  | .paOps => plain firstOpsLaw
  | .paBase => plain (FinalArithmetic.sentence firstSig StageArithmetic.baseQ)
  | .paInd q => plain (FinalArithmetic.sentence firstSig (indQ q))
  | .fixed q => plain (fixedLaw q)

private theorem fixedAt_two_native {P : Type} (p : MLEST.Formula P) :
    FixedAt 2 p ↔ FixedContainerFormula p :=
  fixedAt_two p

def NamedLaw.valid : NamedLaw → Bool
  | .fixed q => fixedTest 2 q
  | _ => true

theorem namedLaw_image (p : MLEST.Formula Names) :
    p ∈ allLaws ↔ ∃ w : NamedLaw, w.valid = true ∧ w.formula = p := by
  constructor
  · rintro (h | ⟨q,h,rfl⟩)
    · rcases h with rfl | rfl | ⟨q,rfl⟩ | ⟨q,rfl⟩
      · exact ⟨.z2Graph,rfl,rfl⟩
      · exact ⟨.z2Base,rfl,rfl⟩
      · exact ⟨.z2Comp q,rfl,rfl⟩
      · exact ⟨.z2Ind q,rfl,rfl⟩
    · rcases h with rfl | rfl | h | ⟨q,h,rfl⟩
      · exact ⟨.powers,rfl,rfl⟩
      · exact ⟨.table,rfl,rfl⟩
      · rcases h with rfl | rfl | ⟨q,rfl⟩
        · exact ⟨.paOps,rfl,rfl⟩
        · exact ⟨.paBase,rfl,rfl⟩
        · exact ⟨.paInd q,rfl,rfl⟩
      · exact ⟨.fixed q,(fixedTest_correct _ _).mpr ((fixedAt_two_native _).mpr h),rfl⟩
  · rintro ⟨w,h,rfl⟩
    cases w with
    | z2Graph => exact Or.inl (Or.inl rfl)
    | z2Base => exact Or.inl (Or.inr (Or.inl rfl))
    | z2Comp q => exact Or.inl (Or.inr (Or.inr (Or.inl ⟨q,rfl⟩)))
    | z2Ind q => exact Or.inl (Or.inr (Or.inr (Or.inr ⟨q,rfl⟩)))
    | powers => exact Or.inr ⟨_,Or.inl rfl,rfl⟩
    | table => exact Or.inr ⟨_,Or.inr (Or.inl rfl),rfl⟩
    | paOps => exact Or.inr ⟨_,Or.inr (Or.inr (Or.inl (Or.inl rfl))),rfl⟩
    | paBase => exact Or.inr ⟨_,Or.inr (Or.inr (Or.inl (Or.inr (Or.inl rfl)))),rfl⟩
    | paInd q => exact Or.inr ⟨_,Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨q,rfl⟩)))),rfl⟩
    | fixed q =>
      exact Or.inr ⟨_,Or.inr (Or.inr (Or.inr
        ⟨q,(fixedAt_two_native _).mp ((fixedTest_correct _ _).mp h),rfl⟩)),rfl⟩

inductive MlestWitness where
  | base (c : Code Nat)
  | finite (labels : List Nat)
  | arithmetic (laws : List NamedLaw)
  | fixed (r : Nat) (p : MLEST.Formula Nat)
  | choice (r : Nat)

def MlestWitness.valid : MlestWitness → Bool
  | .base c => targetTest c
  | .finite _ => true
  | .arithmetic ws => ws.all NamedLaw.valid
  | .fixed r p => decide (2 ≤ r) && fixedTest r p
  | .choice r => decide (2 ≤ r)

def MlestWitness.sentence : MlestWitness → L.Sentence
  | .base c => closeCode (codeFormula c)
  | .finite labels => closeCode (finiteFCode 1 labels)
  | .arithmetic ws => exCloseCode (unaryCode (conjunction (ws.map NamedLaw.formula)))
  | .fixed r p => closeCode (unaryCode (fixedClosedLaw r p))
  | .choice r => closeCode (unaryCode (choiceLaw (P := Empty) r))

noncomputable def MlestWitness.original : MlestWitness → L.Sentence
  | .base c => closeF c.formula
  | .finite labels => closeF (finiteF 1 labels)
  | .arithmetic ws => (unary (conjunction (ws.map NamedLaw.formula)) 0).exClosure
  | .fixed r p => closeF (unary (fixedClosedLaw r p) 0)
  | .choice r => closeF (unary (choiceLaw (P := Empty) r) 0)

theorem MlestWitness.same_models {A : Type} [Nonempty A] [L.Structure A] (w : MlestWitness) :
    A ⊨ w.sentence ↔ A ⊨ w.original := by
  cases w <;> simp [MlestWitness.sentence, MlestWitness.original,
    closeCode_same_models, exCloseCode_same_models, codeFormula_eq, finiteFCode_eq, unaryCode_eq]

private theorem namedList_image (ps : List (MLEST.Formula Names)) (h : ∀ p ∈ ps, p ∈ allLaws) :
    ∃ ws : List NamedLaw, ws.all NamedLaw.valid = true ∧ ws.map NamedLaw.formula = ps := by
  induction ps with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨w,hw,he⟩ := (namedLaw_image p).mp (h p (by simp))
    obtain ⟨ws,hws,eq⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨w::ws,by simp [hw,hws],by simp [he,eq]⟩

theorem mlestWitness_image (s : L.Sentence) :
    s ∈ unlimitedReferenceTheory ↔ ∃ w : MlestWitness, w.valid = true ∧ w.original = s := by
  constructor
  · rintro (((⟨c,h,rfl⟩ | ⟨l,rfl⟩) | ⟨ps,h,rfl⟩) | (⟨r,hr,p,h,rfl⟩ | ⟨r,hr,rfl⟩))
    · exact ⟨.base c,(targetTest_correct _).mpr h,rfl⟩
    · exact ⟨.finite l,rfl,rfl⟩
    · obtain ⟨ws,hws,eq⟩ := namedList_image ps h
      exact ⟨.arithmetic ws,hws,by simp [MlestWitness.original,eq]⟩
    · exact ⟨.fixed r p,by simp [MlestWitness.valid,hr,fixedTest_correct,h],rfl⟩
    · exact ⟨.choice r,by simp [MlestWitness.valid,hr],rfl⟩
  · rintro ⟨w,h,rfl⟩
    cases w with
    | base c => exact Or.inl (Or.inl (Or.inl ⟨c,(targetTest_correct _).mp h,rfl⟩))
    | finite l => exact Or.inl (Or.inl (Or.inr ⟨l,rfl⟩))
    | arithmetic ws =>
      refine Or.inl (Or.inr ⟨ws.map NamedLaw.formula,?_,rfl⟩)
      intro p hp
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
      exact (namedLaw_image _).mpr ⟨w,List.all_eq_true.mp h w hw,rfl⟩
    | fixed r p =>
      have hh : 2 ≤ r ∧ FixedAt r p := by simpa [MlestWitness.valid,fixedTest_correct] using h
      exact Or.inr (Or.inl ⟨r,hh.1,p,hh.2,rfl⟩)
    | choice r => exact Or.inr (Or.inr ⟨r,of_decide_eq_true h,rfl⟩)


inductive ZfcWitness where
  | fixed (i : Nat)
  | separation (p : MLEST.Formula Nat)
  | replacement (p : MLEST.Formula Nat)

def ZfcWitness.openFormula : ZfcWitness → Option (MLEST.Formula Nat)
  | .fixed i => fixedAxioms[i]?
  | .separation p => if belowTest 2 p then some (ZFCReference.separation p) else none
  | .replacement p => if belowTest 2 p then some (ZFCReference.replacement p) else none

def ZfcWitness.sentence (w : ZfcWitness) : Option L.Sentence :=
  w.openFormula.map (fun p => closeCode (unaryCode p))

theorem zfc_open_image (p : MLEST.Formula Nat) :
    (p ∈ fixedAxioms ∨ (∃ q, q.belowLevel 2 ∧ p = separation q) ∨
      (∃ q, q.belowLevel 2 ∧ p = replacement q)) ↔
      ∃ w : ZfcWitness, w.openFormula = some p := by
  constructor
  · rintro (h | ⟨q,h,rfl⟩ | ⟨q,h,rfl⟩)
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
      exact ⟨.fixed i,hi⟩
    · exact ⟨.separation q,by simp [ZfcWitness.openFormula, (belowTest_correct _ _).mpr h]⟩
    · exact ⟨.replacement q,by simp [ZfcWitness.openFormula, (belowTest_correct _ _).mpr h]⟩
  · rintro ⟨w,h⟩
    cases w with
    | fixed i => exact Or.inl (List.mem_iff_getElem?.mpr ⟨i,h⟩)
    | separation q =>
      simp only [ZfcWitness.openFormula] at h
      split at h
      · exact Or.inr (Or.inl ⟨q,(belowTest_correct _ _).mp (by assumption), (Option.some.inj h).symm⟩)
      · contradiction
    | replacement q =>
      simp only [ZfcWitness.openFormula] at h
      split at h
      · exact Or.inr (Or.inr ⟨q,(belowTest_correct _ _).mp (by assumption), (Option.some.inj h).symm⟩)
      · contradiction

def effectiveMlest : L.Theory :=
  {s | ∃ w : MlestWitness, w.valid = true ∧ w.sentence = s}

def effectiveZfc : L.Theory :=
  {s | ∃ w : ZfcWitness, w.sentence = some s}

theorem effectiveMlest_models {A : Type} [Nonempty A] [L.Structure A] :
    (∀ s ∈ effectiveMlest, A ⊨ s) ↔ ∀ s ∈ unlimitedReferenceTheory, A ⊨ s := by
  constructor
  · intro h s hs
    obtain ⟨w,hw,rfl⟩ := (mlestWitness_image s).mp hs
    exact w.same_models.mp (h _ ⟨w,hw,rfl⟩)
  · rintro h s ⟨w,hw,rfl⟩
    exact w.same_models.mpr (h _ ((mlestWitness_image _).mpr ⟨w,hw,rfl⟩))

private theorem zfc_original_image (s : L.Sentence) :
    s ∈ theory ↔ ∃ (w : ZfcWitness) (p : MLEST.Formula Nat), w.openFormula = some p ∧ ZFCReference.sentence p = s := by
  constructor
  · rintro ((⟨p,h,rfl⟩ | ⟨p,h,rfl⟩) | ⟨p,h,rfl⟩)
    · obtain ⟨w,hw⟩ := (zfc_open_image p).mp (Or.inl h)
      exact ⟨w,p,hw,rfl⟩
    · obtain ⟨w,hw⟩ := (zfc_open_image _).mp (Or.inr (Or.inl ⟨p,h,rfl⟩))
      exact ⟨w,_,hw,rfl⟩
    · obtain ⟨w,hw⟩ := (zfc_open_image _).mp (Or.inr (Or.inr ⟨p,h,rfl⟩))
      exact ⟨w,_,hw,rfl⟩
  · rintro ⟨w,p,h,rfl⟩
    rcases (zfc_open_image _).mpr ⟨w,h⟩ with hp | ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩
    · exact Or.inl (Or.inl ⟨p,hp,rfl⟩)
    · exact Or.inl (Or.inr ⟨q,hq,rfl⟩)
    · exact Or.inr ⟨q,hq,rfl⟩

theorem effectiveZfc_models {A : Type} [Nonempty A] [L.Structure A] :
    (∀ s ∈ effectiveZfc, A ⊨ s) ↔ ∀ s ∈ theory, A ⊨ s := by
  have reads (p : MLEST.Formula Nat) :
      A ⊨ closeCode (unaryCode p) ↔ A ⊨ ZFCReference.sentence p := by
    simp [closeCode_same_models, unaryCode_eq, ZFCReference.sentence]
  constructor
  · intro h s hs
    obtain ⟨w,p,hw,rfl⟩ := (zfc_original_image _).mp hs
    exact (reads p).mp (h _ ⟨w,by simp [ZfcWitness.sentence,hw]⟩)
  · rintro h s ⟨w,hw⟩
    obtain ⟨p,hp,eq⟩ := Option.map_eq_some_iff.mp hw
    subst s
    exact (reads p).mpr (h _ ((zfc_original_image _).mpr ⟨w,p,hp,rfl⟩))

end MLEST.Reference.EffectiveClosure
