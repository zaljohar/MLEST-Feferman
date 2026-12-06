import MLEST.Feferman.ProofCodes

namespace MLEST.Reference.EffectiveClosure
open FirstOrder FirstOrder.Language
open MLEST.Reference.FinalExpanded.Logic (quantifyOne quantifyOne_eq)

def existOne {α : Type} (p : L.Formula (α ⊕ Unit)) : L.Formula α :=
  (BoundedFormula.relabel (Sum.map id (fun _ : Unit => (0 : Fin 1))) p).exs

theorem existOne_eq {α : Type} (p : L.Formula (α ⊕ Unit)) :
    existOne p = Formula.iExs Unit p := by
  have eqFor (n : Nat) (e : Unit ≃ Fin n) :
      existOne p = (BoundedFormula.relabel (Sum.map id e) p).exs := by
    have eq : n = 1 := by simpa using (Fintype.card_congr e).symm
    subst n
    have funEq : (e : Unit → Fin 1) = fun _ => 0 := by
      funext _
      exact Subsingleton.elim _ _
    unfold existOne
    rw [funEq]
  unfold Formula.iExs
  apply eqFor

def translateCode {P : Type} (p : MLEST.Formula P) :
    (α : Type) → (Nat → α) → (P → α) → L.Formula α :=
  match p with
  | .eq a b => fun _ s t => atomEq (termName s t a) (termName s t b)
  | .mem n a b => fun _ s t => atomMem n (termName s t a) (termName s t b)
  | .neg q => fun α s t => (translateCode q α s t).not
  | .conj q r => fun α s t => translateCode q α s t ⊓ translateCode r α s t
  | .disj q r => fun α s t => translateCode q α s t ⊔ translateCode r α s t
  | .impl q r => fun α s t => (translateCode q α s t).imp (translateCode r α s t)
  | .iff q r => fun α s t => (translateCode q α s t).iff (translateCode r α s t)
  | .all i q => fun α s t => quantifyOne
      (translateCode q (α ⊕ Unit) (put (Sum.inl ∘ s) i (Sum.inr ())) (Sum.inl ∘ t))
  | .ex i q => fun α s t => existOne
      (translateCode q (α ⊕ Unit) (put (Sum.inl ∘ s) i (Sum.inr ())) (Sum.inl ∘ t))

theorem translateCode_eq {P : Type} (p : MLEST.Formula P) (α : Type)
    (s : Nat → α) (t : P → α) : translateCode p α s t = translate p α s t := by
  induction p generalizing α <;> simp [translateCode, translate, quantifyOne_eq, existOne_eq, *]

def unaryCode {P : Type} (p : MLEST.Formula P) (i : Nat := 0) : F P :=
  translateCode p _ (fun _ => v i) prm

theorem unaryCode_eq {P : Type} (p : MLEST.Formula P) (i : Nat) : unaryCode p i = unary p i :=
  translateCode_eq _ _ _ _

def variableBound {α : Type} [Encodable α] [DecidableEq α] (p : L.Formula α) : Nat :=
  p.freeVarFinset.sup Encodable.encode + 1

def variableSlot {α : Type} [Encodable α] [DecidableEq α]
    (p : L.Formula α) (a : p.freeVarFinset) : Fin (variableBound p) :=
  ⟨Encodable.encode a.val, Nat.lt_succ_of_le (Finset.le_sup a.property)⟩

def boundFormula {α : Type} [Encodable α] [DecidableEq α]
    (p : L.Formula α) : L.BoundedFormula Empty (variableBound p) :=
  BoundedFormula.relabel (n := variableBound p) (k := 0) Sum.inr (p.restrictFreeVar (variableSlot p))

def closeCode {α : Type} [Encodable α] [DecidableEq α] (p : L.Formula α) : L.Sentence :=
  (boundFormula p).alls

def exCloseCode {α : Type} [Encodable α] [DecidableEq α] (p : L.Formula α) : L.Sentence :=
  (boundFormula p).exs

theorem boundFormula_realize {α A : Type} [Encodable α] [DecidableEq α] [L.Structure A]
    (p : L.Formula α) (xs : Fin (variableBound p) → A) (w : α → A)
    (h : ∀ a, xs (variableSlot p a) = w a.val) :
    (boundFormula p).Realize (default : Empty → A) xs ↔ p.Realize w :=
  (Formula.realize_relabel_sumInr _).trans (BoundedFormula.realize_restrictFreeVar w h)

theorem closeCode_realize {α A : Type} [Encodable α] [DecidableEq α] [Nonempty A] [L.Structure A]
    (p : L.Formula α) : A ⊨ closeCode p ↔ ∀ w : α → A, p.Realize w := by
  rw [Sentence.Realize, closeCode, BoundedFormula.realize_alls]
  constructor
  · intro h w
    let xs (i : Fin (variableBound p)) :=
      ((Encodable.decode i.val : Option α).map w).getD (Classical.choice inferInstance)
    exact (boundFormula_realize p xs w (by intro a; simp [xs, variableSlot])).mp (h xs)
  · intro h xs
    let w (a : α) := if ha : a ∈ p.freeVarFinset then xs (variableSlot p ⟨a, ha⟩) else xs ⟨0, Nat.zero_lt_succ _⟩
    exact (boundFormula_realize p xs w (by intro a; simp [w, a.property])).mpr (h w)

theorem exCloseCode_realize {α A : Type} [Encodable α] [DecidableEq α] [Nonempty A] [L.Structure A]
    (p : L.Formula α) : A ⊨ exCloseCode p ↔ ∃ w : α → A, p.Realize w := by
  rw [Sentence.Realize, exCloseCode, BoundedFormula.realize_exs]
  constructor
  · rintro ⟨xs,h⟩
    let w (a : α) := if ha : a ∈ p.freeVarFinset then xs (variableSlot p ⟨a, ha⟩) else xs ⟨0, Nat.zero_lt_succ _⟩
    exact ⟨w,(boundFormula_realize p xs w (by intro a; simp [w, a.property])).mp h⟩
  · rintro ⟨w,h⟩
    let xs (i : Fin (variableBound p)) :=
      ((Encodable.decode i.val : Option α).map w).getD (Classical.choice inferInstance)
    exact ⟨xs,(boundFormula_realize p xs w (by intro a; simp [xs, variableSlot])).mpr h⟩

end MLEST.Reference.EffectiveClosure
