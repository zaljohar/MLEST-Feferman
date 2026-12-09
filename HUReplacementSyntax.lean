import MLEST.AuxiliarySchema
import MLEST.Soundness
import MLEST.HUInfinity.Operations

namespace MLEST.HUInfinity.ReplacementSyntax
open MLEST.Reference
variable {A P Q : Type} {m : Membership A}

/-- Rename free variables by f and give each bound variable a fresh index. -/
def renameTerm (f : Nat → Nat) : Term A → Term A
  | .var i => .var (f i)
  | .par a => .par a

def renameFormula (f : Nat → Nat) (fresh : Nat) : Formula A → Formula A
  | .eq a b => .eq (renameTerm f a) (renameTerm f b)
  | .mem i a b => .mem i (renameTerm f a) (renameTerm f b)
  | .neg p => .neg (renameFormula f fresh p)
  | .conj p q => .conj (renameFormula f fresh p) (renameFormula f fresh q)
  | .disj p q => .disj (renameFormula f fresh p) (renameFormula f fresh q)
  | .impl p q => .impl (renameFormula f fresh p) (renameFormula f fresh q)
  | .iff p q => .iff (renameFormula f fresh p) (renameFormula f fresh q)
  | .all i p => .all fresh (renameFormula (put f i fresh) (fresh + 1) p)
  | .ex i p => .ex fresh (renameFormula (put f i fresh) (fresh + 1) p)

theorem renameFormula_below (p : Formula A) (f : Nat → Nat)
    (fresh n : Nat) : (renameFormula f fresh p).belowLevel n ↔ p.belowLevel n := by
  induction p generalizing f fresh <;> simp_all [renameFormula, Formula.belowLevel]

theorem eval_renameTerm (a : Term A) (f : Nat → Nat) (e v : Nat → A)
    (he : ∀ i, v (f i) = e i) : (renameTerm f a).eval v = a.eval e := by
  cases a with
  | var i => exact he i
  | par a => rfl

theorem fresh_put (f : Nat → Nat) (fresh i : Nat) (e v : Nat → A)
    (hf : ∀ j, f j < fresh) (he : ∀ j, v (f j) = e j) (x : A) :
    (∀ j, put f i fresh j < fresh + 1) ∧
    (∀ j, put v fresh x (put f i fresh j) = put e i x j) := by
  constructor
  · intro j
    by_cases h : j = i
    · simp [put, h]
    · simpa [put, h] using Nat.lt_succ_of_lt (hf j)
  · intro j
    by_cases h : j = i
    · simp [put, h]
    · simp [put, h, Nat.ne_of_lt (hf j), he]

theorem eval_renameFormula (p : Formula A) (f : Nat → Nat)
    (fresh : Nat) (e v : Nat → A) (hf : ∀ i, f i < fresh)
    (he : ∀ i, v (f i) = e i) :
    (renameFormula f fresh p).eval m v ↔ p.eval m e := by
  induction p generalizing f fresh e v with
  | eq a b => simp [renameFormula, Formula.eval, eval_renameTerm, he]
  | mem i a b => simp [renameFormula, Formula.eval, eval_renameTerm, he]
  | neg p ih => simp [renameFormula, Formula.eval, ih f fresh e v hf he]
  | conj p q ih₁ ih₂ =>
      simp [renameFormula, Formula.eval, ih₁ f fresh e v hf he, ih₂ f fresh e v hf he]
  | disj p q ih₁ ih₂ =>
      simp [renameFormula, Formula.eval, ih₁ f fresh e v hf he, ih₂ f fresh e v hf he]
  | impl p q ih₁ ih₂ =>
      simp [renameFormula, Formula.eval, ih₁ f fresh e v hf he, ih₂ f fresh e v hf he]
  | iff p q ih₁ ih₂ =>
      simp [renameFormula, Formula.eval, ih₁ f fresh e v hf he, ih₂ f fresh e v hf he]
  | all i p ih =>
      simp only [renameFormula, Formula.eval]
      apply forall_congr'
      intro x
      obtain ⟨h₁, h₂⟩ := fresh_put f fresh i e v hf he x
      exact ih _ _ _ _ h₁ h₂
  | ex i p ih =>
      simp only [renameFormula, Formula.eval]
      apply exists_congr
      intro x
      obtain ⟨h₁, h₂⟩ := fresh_put f fresh i e v hf he x
      exact ih _ _ _ _ h₁ h₂


theorem renameFormula_map (g : P → Q) (p : Formula P) (f : Nat → Nat) (k : Nat) :
    mapFormula g (renameFormula f k p) = renameFormula f k (mapFormula g p) := by
  have ht (f : Nat → Nat) (t : Term P) : mapTerm g (renameTerm f t) = renameTerm f (mapTerm g t) := by
    cases t <;> rfl
  induction p generalizing f k <;> simp [renameFormula, mapFormula, *]

def relationAt (p : Formula P) (x y : Nat) : Formula P :=
  renameFormula (fun j => if j = 0 then x else y) (max x y + 1) p

def pairSat (m : Membership A) (p : Formula A) (x y : A) : Prop :=
  p.eval m (put (fun _ => y) 0 x)

theorem relationAt_eval (p : Formula A) (e : Nat → A) (x y : Nat) :
    (relationAt p x y).eval m e ↔ pairSat m p (e x) (e y) := by
  apply eval_renameFormula
  · intro i
    split <;> omega
  · intro i
    by_cases h : i = 0 <;> simp [put, h]

def replacementLaw (p : Formula P) : Formula P :=
  .all 0 (.impl
    (.all 1 (.impl (.mem 1 (.var 1) (.var 0))
      (.ex 2 (.conj (relationAt p 1 2)
        (.all 3 (.impl (relationAt p 1 3) (.eq (.var 3) (.var 2))))))))
    (.ex 4 (.all 2 (.iff (.mem 1 (.var 2) (.var 4))
      (.ex 1 (.conj (.mem 1 (.var 1) (.var 0)) (relationAt p 1 2)))))))

theorem replacementLaw_map (f : P → Q) (p : Formula P) :
    mapFormula f (replacementLaw p) = replacementLaw (mapFormula f p) := by
  simp [replacementLaw, relationAt, mapFormula, renameFormula_map, mapTerm]

def ReplacementInstance (m : Membership A) (p : Formula A) : Prop :=
  ∀ X, (∀ x, m 1 x X → ∃! y, pairSat m p x y) →
    ∃ Y, ∀ y, m 1 y Y ↔ ∃ x, m 1 x X ∧ pairSat m p x y

theorem replacementLaw_eval (p : Formula A) (e : Nat → A) :
    (replacementLaw p).eval m e ↔ ReplacementInstance m p := by
  simp [replacementLaw, Formula.eval, Term.eval, relationAt_eval, put,
    ReplacementInstance, ExistsUnique]

/-- The individual first-order sentences, with parameters abstracted and
universally closed inside the realm of quantification. -/
def closedReplacement (p : Formula Nat) : Formula Empty :=
  closeAll (abstractFormula id (replacementLaw p))

theorem closedReplacement_iff [Nonempty A] (p : Formula Nat) :
    AuxValid m (closedReplacement p) ↔ ∀ t : Nat → A, ReplacementInstance m (mapFormula t p) := by
  rw [closedReplacement, auxValid_closeAll, ← schemaValid_abstract m _ id Function.injective_id]
  unfold SchemaValid
  constructor
  · intro h t
    exact (replacementLaw_eval _ (fun _ => Classical.choice inferInstance)).mp
      (replacementLaw_map t p ▸ h t (fun _ => Classical.choice inferInstance))
  · intro h t e
    rw [replacementLaw_map]
    exact (replacementLaw_eval _ e).mpr (h t)

theorem all_closedReplacement_iff [Nonempty A] :
    (∀ p, AuxValid m (closedReplacement p)) ↔ ∀ p : Formula A, ReplacementInstance m p := by
  constructor
  · intro h p
    obtain ⟨q, t, rfl, _⟩ := recode p
    exact (closedReplacement_iff q).mp (h q) t
  · intro h p
    exact (closedReplacement_iff p).mpr (fun t => h (mapFormula t p))

/-- Guard quantifiers by the desired domain and replace atomic membership
by the ambient relation with index r. -/
def relativize (guard : Nat → Formula P) (r : Nat) : Formula P → Formula P
  | .eq a b => .eq a b
  | .mem _ a b => .mem r a b
  | .neg p => .neg (relativize guard r p)
  | .conj p q => .conj (relativize guard r p) (relativize guard r q)
  | .disj p q => .disj (relativize guard r p) (relativize guard r q)
  | .impl p q => .impl (relativize guard r p) (relativize guard r q)
  | .iff p q => .iff (relativize guard r p) (relativize guard r q)
  | .all i p => .all i (.impl (guard i) (relativize guard r p))
  | .ex i p => .ex i (.conj (guard i) (relativize guard r p))

theorem relativize_low (guard : Nat → Formula P) (r n : Nat)
    (low : ∀ i, (guard i).belowLevel n) (hr : 1 ≤ r ∧ r < n) (p : Formula P) :
    (relativize guard r p).belowLevel n := by
  induction p <;> simp_all [relativize, Formula.belowLevel]

def restrictedMembership (m : Membership A) (r : Nat) (domain : A → Prop) :
    Membership (Subtype domain) := fun _ x y => m r x.val y.val

private theorem guarded_term_eval {domain : A → Prop} (t : P → Subtype domain)
    (e : Nat → A) (v : Nat → Subtype domain) (a : Term P)
    (h : ∀ i ∈ termNames a, e i = (v i).val) :
    (mapTerm (Subtype.val ∘ t) a).eval e = ((mapTerm t a).eval v).val := by
  cases a with
  | var i => exact h i (by simp [termNames])
  | par a => rfl

theorem relativize_eval {domain : A → Prop} (guard : Nat → Formula A)
    (t : P → Subtype domain) (r : Nat)
    (correct : ∀ i e, (guard i).eval m e ↔ domain (e i))
    (p : Formula P) (e : Nat → A) (v : Nat → Subtype domain)
    (related : ∀ i ∈ formulaNames p, e i = (v i).val) :
    (relativize guard r (mapFormula (Subtype.val ∘ t) p)).eval m e ↔
      (mapFormula t p).eval (restrictedMembership m r domain) v := by
  induction p generalizing e v with
  | eq a b =>
      have ha := guarded_term_eval t e v a (fun i hi => related i (List.mem_append_left _ hi))
      have hb := guarded_term_eval t e v b (fun i hi => related i (List.mem_append_right _ hi))
      simp only [relativize, Formula.eval, mapFormula, ha, hb, Subtype.ext_iff]
  | mem n a b =>
      have ha := guarded_term_eval t e v a (fun i hi => related i (List.mem_append_left _ hi))
      have hb := guarded_term_eval t e v b (fun i hi => related i (List.mem_append_right _ hi))
      simp only [relativize, Formula.eval, mapFormula, ha, hb, restrictedMembership]
  | neg p ih => exact not_congr (ih e v related)
  | conj p q ih₁ ih₂ =>
      exact and_congr (ih₁ e v (fun i hi => related i (List.mem_append_left _ hi)))
        (ih₂ e v (fun i hi => related i (List.mem_append_right _ hi)))
  | disj p q ih₁ ih₂ =>
      exact or_congr (ih₁ e v (fun i hi => related i (List.mem_append_left _ hi)))
        (ih₂ e v (fun i hi => related i (List.mem_append_right _ hi)))
  | impl p q ih₁ ih₂ =>
      exact imp_congr (ih₁ e v (fun i hi => related i (List.mem_append_left _ hi)))
        (ih₂ e v (fun i hi => related i (List.mem_append_right _ hi)))
  | iff p q ih₁ ih₂ =>
      exact iff_congr (ih₁ e v (fun i hi => related i (List.mem_append_left _ hi)))
        (ih₂ e v (fun i hi => related i (List.mem_append_right _ hi)))
  | all i p ih =>
      simp only [relativize, mapFormula, Formula.eval, correct]
      simp only [put]
      have step (x : Subtype domain) := ih (put e i x.val) (put v i x) (by
        intro k hk
        by_cases eq : k = i
        · subst k; simp [put]
        · simp [put, eq, related k (List.mem_cons_of_mem _ hk)])
      exact ⟨fun h x => (step x).mp (h x.val x.property),
        fun h x hx => (step ⟨x, hx⟩).mpr (h ⟨x, hx⟩)⟩
  | ex i p ih =>
      simp only [relativize, mapFormula, Formula.eval, correct]
      simp only [put]
      have step (x : Subtype domain) := ih (put e i x.val) (put v i x) (by
        intro k hk
        by_cases eq : k = i
        · subst k; simp [put]
        · simp [put, eq, related k (List.mem_cons_of_mem _ hk)])
      exact ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, (step ⟨x, hx⟩).mp h⟩,
        fun ⟨x, h⟩ => ⟨x.val, x.property, (step x).mpr h⟩⟩

def guardList (guard : Nat → Formula P) : List Nat → Formula P
  | [] => .eq (.var 0) (.var 0)
  | i :: l => .conj (guard i) (guardList guard l)

theorem guardList_eval {domain : A → Prop} (guard : Nat → Formula P) (t : P → A)
    (correct : ∀ i e, (mapFormula t (guard i)).eval m e ↔ domain (e i))
    (l : List Nat) (e : Nat → A) :
    (mapFormula t (guardList guard l)).eval m e ↔ ∀ i ∈ l, domain (e i) := by
  induction l <;> simp [guardList, mapFormula, Formula.eval, *]

def guardedClosure (guard : Nat → Formula P) (r : Nat) (q : Formula Empty) : Formula P :=
  closeAll (.impl (guardList guard (formulaNames q))
    (relativize guard r (mapFormula Empty.elim q)))

theorem guardedClosure_iff [Nonempty A] {domain : A → Prop} [Nonempty (Subtype domain)]
    (guard : Nat → Formula P) (t : P → A) (r : Nat)
    (correct : ∀ i e, (mapFormula t (guard i)).eval m e ↔ domain (e i))
    (q : Formula Empty) :
    (∀ x, (mapFormula t (guardedClosure guard r q)).sat m x) ↔
      OpenValid (restrictedMembership m r domain) q := by
  classical
  let q' : Formula P := mapFormula Empty.elim q
  let t' : Empty → Subtype domain := Empty.elim
  have mapRel (p : Formula P) :
      mapFormula t (relativize guard r p) =
        relativize (fun i => mapFormula t (guard i)) r (mapFormula t p) := by
    induction p <;> simp [relativize, mapFormula, *]
  have agree (e : Nat → A) (v : Nat → Subtype domain)
      (h : ∀ i ∈ formulaNames q, e i = (v i).val) :
      (mapFormula t (relativize guard r q')).eval m e ↔
        (mapFormula t' q).eval (restrictedMembership m r domain) v := by
    have emptyMap : t ∘ (Empty.elim : Empty → P) =
        Subtype.val ∘ t' := funext (fun x => x.elim)
    change (mapFormula t (relativize guard r (mapFormula Empty.elim q))).eval m e ↔ _
    rw [mapRel, map_comp, emptyMap]
    exact relativize_eval _ t' r correct q e v h
  have close :
      (∀ x, (mapFormula t (guardedClosure guard r q)).sat m x) ↔
      ∀ e, (∀ i ∈ formulaNames q, domain (e i)) →
        (mapFormula t (relativize guard r q')).eval m e := by
    unfold guardedClosure Formula.sat
    simp only [closeAll_map, closeAll_eval, mapFormula, Formula.eval,
      guardList_eval guard t correct]
    exact ⟨fun h => h (Classical.choice inferInstance), fun h _ => h⟩
  rw [close]
  constructor
  · intro h v
    exact (agree (fun i => (v i).val) v (fun _ _ => rfl)).mp
      (h (fun i => (v i).val) (fun i _ => (v i).property))
  · intro h e he
    let v : Nat → Subtype domain :=
      fun i => if hi : domain (e i) then ⟨e i, hi⟩ else Classical.choice inferInstance
    have hv (i : Nat) (hi : i ∈ formulaNames q) : e i = (v i).val := by simp [v, he i hi]
    exact (agree e v hv).mpr (h v)

def openReplacement (p : Formula Nat) : Formula Empty :=
  abstractFormula id (replacementLaw p)

theorem openReplacement_low (p : Formula Nat) (hp : p.belowLevel 2) :
    (openReplacement p).belowLevel 2 := by
  apply (abstractFormula_low _ _ _).mpr
  simp [replacementLaw, Formula.belowLevel, relationAt, renameFormula_below, hp]

theorem openReplacement_iff [Nonempty A] (p : Formula Nat) :
    OpenValid m (openReplacement p) ↔ ∀ t : Nat → A, ReplacementInstance m (mapFormula t p) :=
  (auxValid_closeAll m _).symm.trans (closedReplacement_iff p)

theorem all_openReplacement_iff [Nonempty A] :
    (∀ p : Formula Nat, p.belowLevel 2 → OpenValid m (openReplacement p)) ↔
      ∀ p : Formula A, p.belowLevel 2 → ReplacementInstance m p := by
  constructor
  · intro h p hp
    obtain ⟨q, t, rfl, _⟩ := recode p
    exact (openReplacement_iff q).mp (h q ((map_below _ _ _).mp hp)) t
  · intro h p hp
    exact (openReplacement_iff p).mpr (fun t => h _ ((map_below _ _ _).mpr hp))

theorem guardedClosure_low (guard : Nat → Formula P) (r n : Nat)
    (low : ∀ i, (guard i).belowLevel n) (hr : 1 ≤ r ∧ r < n) (q : Formula Empty) :
    (guardedClosure guard r q).belowLevel n := by
  have guardLow (l : List Nat) : (guardList guard l).belowLevel n := by
    induction l <;> simp [guardList, Formula.belowLevel, *]
  exact (closeAll_low _ _).mpr ⟨guardLow _, relativize_low guard r n low hr _⟩

end MLEST.HUInfinity.ReplacementSyntax

#print axioms MLEST.HUInfinity.ReplacementSyntax.guardedClosure_iff
