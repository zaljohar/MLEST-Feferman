import MLEST.Feferman.Operational.AlgebraicRelationSemantics
import MLEST.Feferman.Operational.AlgebraicClosedFormulas
import Mathlib.ModelTheory.Semantics

namespace MLEST.Feferman.Operational.AlgebraicTranslation

open FirstOrder
open MLEST.MRPPT MLEST.Feferman MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
variable {A : Type} {m : Membership A} {L : Language.{0,0}}

structure Labels (L : Language.{0,0}) (A : Type) where
  functionSymbol : ∀ {n}, L.Functions n → A
  inputCode : ∀ {n}, L.Functions n → A
  fullCode : ∀ {n}, L.Functions n → A
  output : ∀ {n}, L.Functions n → A
  input : ∀ {n}, L.Functions n → Fin n → A
  relationSymbol : ∀ {n}, L.Relations n → A
  relationCode : ∀ {n}, L.Relations n → A
  coordinate : ∀ {n}, L.Relations n → Fin n → A

def pack : {n : Nat} → (Fin n → A) → (Fin n → AlgTerm A) → AlgArgs A
  | 0, _, _ => .nil
  | n+1, c, t => .cons (c 0) (t 0) (pack (fun i : Fin n => c i.succ) (fun i => t i.succ))

theorem pack_value {n : Nat} (c : Fin n → A) (t : Fin n → AlgTerm A)
    (R : A) (e : Nat → A) (q : A) :
    argsValue m R e (pack c t) q ↔
      ∀ i, ∃ y, termValue m R e (t i) y ∧ Graph2 m q (c i) y := by
  induction n with
  | zero => simp [pack, argsValue]
  | succ n ih =>
    rw [Fin.forall_fin_succ]
    exact and_congr Iff.rfl (ih _ _)

def lowerTerm {V : Type} (D : Labels L A) (slot : V → Nat) : L.Term V → AlgTerm A
  | .var i => .var (slot i)
  | .func f ts => .app (D.functionSymbol f) (D.inputCode f) (D.fullCode f)
      (D.output f) (pack (D.input f) (fun i => lowerTerm D slot (ts i)))

def slot {V : Type} (free : V → Nat) {n : Nat} : V ⊕ Fin n → Nat :=
  Sum.elim (fun i => 2*(free i)) (fun i => 2*i.val+1)

def lowerFormula {V : Type} (D : Labels L A) (free : V → Nat) :
    ∀ {n}, L.BoundedFormula V n → AlgFormula A
  | _, .falsum => .neg (.all 0 (.eq (.var 0) (.var 0)))
  | _, .equal t u => .eq (lowerTerm D (slot free) t) (lowerTerm D (slot free) u)
  | _, .rel r ts => .rel (D.relationSymbol r) (D.relationCode r)
      (pack (D.coordinate r) (fun i => lowerTerm D (slot free) (ts i)))
  | _, .imp p q => .disj (.neg (lowerFormula D free p)) (lowerFormula D free q)
  | n, .all p => .all (2*n+1) (lowerFormula D free p)

abbrev Carrier (m : Membership A) (X : A) := {x : A // m 2 x X}

structure ReadsStructure (D : Labels L A) (m : Membership A) (X R : A)
    [L.Structure (Carrier m X)] : Prop where
  function : ∀ {n} (f : L.Functions n) (xs : Fin n → Carrier m X) (y : A),
    (∃ q, Graph2 m R (D.functionSymbol f) q ∧
      (∀ i, Graph2 m q (D.input f i) (xs i).val) ∧ Graph2 m q (D.output f) y) ↔
    y = (Language.Structure.funMap f xs).val
  relation : ∀ {n} (r : L.Relations n) (xs : Fin n → Carrier m X),
    (∃ q, Graph2 m R (D.relationSymbol r) q ∧
      ∀ i, Graph2 m q (D.coordinate r i) (xs i).val) ↔ Language.Structure.RelMap r xs

theorem lowerTerm_correct {V : Type} {X R : A} [L.Structure (Carrier m X)]
    {D : Labels L A} (H : ReadsStructure D m X R)
    (s : V → Nat) (v : V → Carrier m X) (e : Nat → A) (hv : ∀ i, e (s i) = (v i).val)
    (t : L.Term V) (y : A) :
    termValue m R e (lowerTerm D s t) y ↔ y = (t.realize v).val := by
  induction t generalizing y with
  | var i =>
    change e (s i) = y ↔ y = (v i).val
    rw [hv, eq_comm]
  | func f ts ih =>
    simp only [lowerTerm, termValue, pack_value, Language.Term.realize_func, ih]
    simpa only [exists_eq_left] using H.function f (fun i => (ts i).realize v) y

theorem lowerFormula_correct {X R : A} [L.Structure (Carrier m X)]
    {D : Labels L A} (H : ReadsStructure D m X R)
    {V : Type} (free : V → Nat) {n : Nat} (p : L.BoundedFormula V n) (v : V → Carrier m X)
    (xs : Fin n → Carrier m X) (e : Nat → A)
    (hv : ∀ i, e (slot free i) = ((Sum.elim v xs) i).val) :
    (lowerFormula D free p).realize m X R e ↔ p.Realize v xs := by
  classical
  induction p generalizing e with
  | falsum => simp [lowerFormula, AlgFormula.realize, termValue, Language.BoundedFormula.Realize]
  | equal t u =>
    simp only [lowerFormula, AlgFormula.realize, lowerTerm_correct H (slot free) (Sum.elim v xs) e hv,
      Language.BoundedFormula.Realize, exists_eq_left, Subtype.val_inj]
  | rel r ts =>
    simp only [lowerFormula, AlgFormula.realize, pack_value,
      lowerTerm_correct H (slot free) (Sum.elim v xs) e hv, exists_eq_left, Language.BoundedFormula.Realize]
    exact H.relation r _
  | imp p q ihp ihq =>
    simp only [lowerFormula, AlgFormula.realize, ihp xs e hv, ihq xs e hv,
      Language.BoundedFormula.realize_imp, or_iff_not_imp_left, not_not]
  | @all n p ih =>
    rw [Language.BoundedFormula.realize_all]
    change (∀ y, m 2 y X → (lowerFormula D free p).realize m X R (put e (2*n+1) y)) ↔ _
    have step (y : Carrier m X) (i : V ⊕ Fin (n+1)) :
        put e (2*n+1) y.val (slot free i) = (Sum.elim v (Fin.snoc xs y) i).val := by
      cases i with
      | inl a =>
        have h := hv (Sum.inl a)
        change e (2*(free a)) = (v a).val at h
        simpa [slot, put, show 2*(free a) ≠ 2*n+1 by omega] using h
      | inr i =>
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [slot, put]
        · have h := hv (Sum.inr j)
          change e (2*j.val+1) = (xs j).val at h
          simpa [slot, put, Nat.ne_of_lt j.isLt] using h
    exact ⟨fun h y => (ih _ _ (step y)).mp (h y.val y.property),
      fun h y hy => (ih _ _ (step ⟨y,hy⟩)).mpr (h ⟨y,hy⟩)⟩

theorem firstOrderCompile_correct {X R : A} [L.Structure (Carrier m X)]
    {D : Labels L A} (H : ReadsStructure D m X R)
    {V : Type} (free : V → Nat) {n : Nat} (p : L.BoundedFormula V n) (v : V → Carrier m X)
    (xs : Fin n → Carrier m X) (env : Nat → MLEST.Term A) (k : Nat)
    (fresh : ∀ i, Before k (env i)) (e : Nat → A)
    (hv : ∀ i, (env (slot free i)).eval e = ((Sum.elim v xs) i).val) :
    (ordinaryCompile (.par X) (.par R) env k (lowerFormula D free p)).belowLevel 3 ∧
    ((ordinaryCompile (.par X) (.par R) env k (lowerFormula D free p)).eval m e ↔ p.Realize v xs) := by
  refine ⟨ordinaryCompile_below _ _ _ _ _, ?_⟩
  exact (ordinaryCompile_correct (.par X) (.par R) env k (lowerFormula D free p) trivial trivial fresh e).trans
    (lowerFormula_correct H free p v xs _ hv)

structure FunctionLabelsValid (D : Labels L A) (m : Membership A) (sig ops : A) : Prop where
  operation : ∀ {n} (f : L.Functions n),
    Ter m 2 ops (D.functionSymbol f) (D.inputCode f) (D.output f)
  signature : ∀ {n} (f : L.Functions n),
    Graph2 m sig (D.functionSymbol f) (D.fullCode f)
  distinct : ∀ {n} (f : L.Functions n), (List.ofFn (D.input f)).Nodup
  covers : ∀ {n} (f : L.Functions n) i, i ∈ List.ofFn (D.input f) ↔ m 2 i (D.inputCode f)

theorem represented_function_value {D : Labels L A} {sig ops X R : A}
    (U : GraphModel m) (S : MixedSignature m sig ops) (V : MixedValid m sig ops X R)
    (H : FunctionLabelsValid D m sig ops) {n : Nat} (f : L.Functions n)
    (xs : Fin n → Carrier m X) :
    ∃ y : Carrier m X, ∀ z : A,
      (∃ q, Graph2 m R (D.functionSymbol f) q ∧
        (∀ i, Graph2 m q (D.input f i) (xs i).val) ∧ Graph2 m q (D.output f) z) ↔ z = y.val := by
  let l := List.ofFn (fun i => (D.input f i, (xs i).val))
  have coords : l.map Prod.fst = List.ofFn (D.input f) := by
    simp [l, List.map_ofFn, Function.comp_def]
  obtain ⟨p,hp,he⟩ := finite_tuple_graph (X := X) U l
    (by rw [coords]; exact H.distinct f) (fun i => by rw [coords]; exact H.covers f i)
    (fun i x h => by
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp h
      have e : (xs j).val = x := congrArg Prod.snd hj
      exact e ▸ (xs j).property)
  obtain ⟨y,hy,unique⟩ := V.2 _ _ _ _ (H.operation f) (H.signature f) p hp
  refine ⟨⟨y,hy.1⟩,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,inputs,out⟩
    have map := table_tuple_typed V.1 S.1 (H.signature f) hq
    apply unique z
    refine ⟨(graph_endpoints map out).2,q,map,hq,out,?_⟩
    intro i x hx
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp ((he i x).mp hx)
    obtain ⟨a,b⟩ := Prod.mk.inj hj
    rw [← a, ← b]
    exact inputs j
  · rintro rfl
    obtain ⟨q,_,hq,out,ext⟩ := hy.2
    exact ⟨q,hq,fun i => ext _ _ ((he _ _).mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)),out⟩

noncomputable def representedStructure {D : Labels L A} {sig ops X R : A}
    (U : GraphModel m) (S : MixedSignature m sig ops) (V : MixedValid m sig ops X R)
    (H : FunctionLabelsValid D m sig ops) : L.Structure (Carrier m X) where
  funMap f xs := Classical.choose (represented_function_value U S V H f xs)
  RelMap r xs := ∃ q, Graph2 m R (D.relationSymbol r) q ∧
    ∀ i, Graph2 m q (D.coordinate r i) (xs i).val

theorem representedStructure_reads {D : Labels L A} {sig ops X R : A}
    (U : GraphModel m) (S : MixedSignature m sig ops) (V : MixedValid m sig ops X R)
    (H : FunctionLabelsValid D m sig ops) :
    @ReadsStructure A L D m X R (representedStructure U S V H) := by
  letI := representedStructure U S V H
  exact ⟨fun f xs => Classical.choose_spec (represented_function_value U S V H f xs), fun _ _ => Iff.rfl⟩

theorem standard_sentence_correct {D : Labels L A} {sig ops X R : A}
    (U : GraphModel m) (S : MixedSignature m sig ops) (V : MixedValid m sig ops X R)
    (H : FunctionLabelsValid D m sig ops) (p : L.Sentence) :
    letI := representedStructure U S V H
    SentenceHolds m X R (lowerFormula D Empty.elim p) ↔ (Carrier m X) ⊨ p := by
  letI := representedStructure U S V H
  have semantics (e : Nat → A) :=
    lowerFormula_correct (representedStructure_reads U S V H) Empty.elim p Empty.elim Fin.elim0 e
      (fun i => Sum.elim (fun a => a.elim) (fun a => Fin.elim0 a) i)
  have truth : ((Carrier m X) ⊨ p) ↔ Language.BoundedFormula.Realize p (Empty.elim : Empty → Carrier m X) Fin.elim0 := by
    unfold Language.Sentence.Realize Language.Formula.Realize
    have f : (default : Empty → Carrier m X) = Empty.elim := by funext i; cases i
    have g : (default : Fin 0 → Carrier m X) = Fin.elim0 := by funext i; exact False.elim (Nat.not_lt_zero _ i.isLt)
    rw [f,g]
  rw [truth]
  constructor
  · intro h
    exact (semantics (fun _ => X)).mp (h _)
  · intro h e
    exact (semantics e).mpr h

end MLEST.Feferman.Operational.AlgebraicTranslation
