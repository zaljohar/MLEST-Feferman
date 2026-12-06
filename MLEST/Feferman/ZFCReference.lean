import MLEST.Feferman.ReferenceConsistency

/-! A first-order ZFC axiom presentation in the one-relation fragment of the
existing reference language. Its consistency predicate uses the existing
finitary calculus. -/
namespace MLEST.Feferman.ZFCReference

open MLEST.Reference MLEST.Reference.FinalExpanded
open FirstOrder FirstOrder.Language
open MLEST.Reference.NativeInduction (renameFormula)

private abbrev F := MLEST.Formula Nat
private abbrev E (x y : Nat) : F := .mem 1 (.var x) (.var y)
private abbrev Q (x y : Nat) : F := .eq (.var x) (.var y)
private abbrev all := @MLEST.Formula.all Nat
private abbrev ex := @MLEST.Formula.ex Nat
private abbrev sub (x y z : Nat) : F := all z (.impl (E z x) (E z y))
private abbrev emptyAt (x z : Nat) : F := all z (.neg (E z x))

def extensionality : F :=
  all 0 (all 1 (.impl (all 2 (.iff (E 2 0) (E 2 1))) (Q 0 1)))

def emptySet : F := ex 0 (emptyAt 0 1)

def pairing : F := all 0 (all 1 (ex 2 (all 3 (.iff (E 3 2) (.disj (Q 3 0) (Q 3 1))))))

def unionSet : F :=
  all 0 (ex 1 (all 2 (.iff (E 2 1) (ex 3 (.conj (E 2 3) (E 3 0))))))

def powerSet : F := all 0 (ex 1 (all 2 (.iff (E 2 1) (sub 2 0 3))))

def infinity : F := ex 0 (.conj
  (ex 1 (.conj (E 1 0) (emptyAt 1 2)))
  (all 1 (.impl (E 1 0) (ex 2 (.conj (E 2 0) (all 3 (.iff (E 3 2) (.disj (E 3 1) (Q 3 1)))))))))

def foundation : F := all 0 (.impl (ex 1 (E 1 0))
  (ex 1 (.conj (E 1 0) (all 2 (.impl (E 2 0) (.neg (E 2 1)))))))

-- Choice for pairwise disjoint families of nonempty sets.
def choice : F :=
  let inhabited := all 1 (.impl (E 1 0) (ex 2 (E 2 1)))
  let disjoint := all 1 (all 2 (.impl (.conj (E 1 0) (.conj (E 2 0) (.neg (Q 1 2))))
    (all 3 (.impl (E 3 1) (.neg (E 3 2))))))
  let selector := ex 4 (all 1 (.impl (E 1 0) (ex 2
    (.conj (E 2 1) (.conj (E 2 4) (all 3 (.impl (.conj (E 3 1) (E 3 4)) (Q 3 2))))))))
  all 0 (.impl (.conj inhabited disjoint) selector)

-- Parameters use .par and are universally closed by sentence. The unary
-- schema reads slot 0, and the binary schema reads slots 0 and 1.
-- Other free slots are identified with the displayed last argument.
def separation (p : F) : F :=
  all 0 (ex 1 (all 10 (.iff (E 10 1) (.conj (E 10 0) (renameFormula (fun _ => 10) p)))))

private def binarySlots (x y : Nat) (i : Nat) : Nat := if i = 0 then x else y

def replacement (p : F) : F :=
  let q := renameFormula (binarySlots 10 11) p
  let q' := renameFormula (binarySlots 10 12) p
  let functional := all 10 (.impl (E 10 0) (ex 11 (.conj q (all 12 (.impl q' (Q 12 11))))))
  let image := ex 1 (all 11 (.iff (E 11 1) (ex 10 (.conj (E 10 0) q))))
  all 0 (.impl functional image)

noncomputable def sentence (p : F) : L.Sentence := closeF (unary p 0)

def fixedAxioms : List F :=
  [extensionality, emptySet, pairing, unionSet, powerSet, infinity, foundation, choice]

def theory : L.Theory :=
  {s | ∃ p ∈ fixedAxioms, s = sentence p} ∪
  {s | ∃ p : F, p.belowLevel 2 ∧ s = sentence (separation p)} ∪
  {s | ∃ p : F, p.belowLevel 2 ∧ s = sentence (replacement p)}

def Consistent : Prop := ¬ Logic.Derives theory Empty [] (⊥ : L.Formula Empty)

private theorem sentence_realize {A : Type} [Nonempty A] [L.Structure A] (p : F) :
    A ⊨ sentence p ↔
      ∀ (parameters : Nat → A) (a : A),
        (mapFormula parameters p).sat (membershipOf A) a := by
  rw [sentence, closeF_realize]
  constructor
  · intro h parameters a
    exact (unary_realize p 0 (Sum.elim parameters (fun _ => a))).mp (h _)
  · intro h w
    exact (unary_realize p 0 w).mpr (h (w ∘ prm) (w (v 0)))

def Separation (m : Membership A) : Prop :=
  ∀ (p : F), p.belowLevel 2 → ∀ (t : Nat → A) (a : A),
    ∃ b, ∀ x, m 1 x b ↔ m 1 x a ∧ (mapFormula t p).sat m x

theorem separation_eval {A : Type} (m : Membership A) (t : Nat → A) (p : F) (e : Nat → A) :
    (mapFormula t (separation p)).eval m e ↔
      ∀ a, ∃ b, ∀ x, m 1 x b ↔ m 1 x a ∧ (mapFormula t p).sat m x := by
  simp only [separation, mapFormula, MLEST.Formula.eval, mapTerm, MLEST.Term.eval]
  have read (w : Nat → A) :=
    NativeInduction.rename_correct m t 10 (by decide) p (fun _ => 10)
      (fun _ => Or.inl rfl) (fun _ => w 10) w (fun _ => rfl)
  simp only [read, put, Nat.reduceEqDiff, ite_true, ite_false, MLEST.Formula.sat]

theorem separation_fidelity {A : Type} [Nonempty A] [L.Structure A] :
    (∀ p : F, p.belowLevel 2 → A ⊨ sentence (separation p)) ↔ Separation (membershipOf A) := by
  constructor
  · intro h p hp t a
    let x : A := Classical.choice inferInstance
    exact (separation_eval _ t p (fun _ => x)).mp ((sentence_realize _).mp (h p hp) t x) a
  · intro h p hp
    exact (sentence_realize _).mpr fun t a => (separation_eval _ t p (fun _ => a)).mpr (h p hp t)

private theorem rename_eval {A : Type} (m : Membership A) (t : Nat → A) (p : F)
    (s : Nat → Nat) (hs : ∀ i, s i < 32 ∨ s i = i+32) (w : Nat → A) :
    (mapFormula t (renameFormula s p)).eval m w ↔ (mapFormula t p).eval m (w ∘ s) := by
  have atom (a : MLEST.Term Nat) (s : Nat → Nat) (w : Nat → A) :
      (mapTerm t (NativeInduction.renameTerm s a)).eval w = (mapTerm t a).eval (w ∘ s) := by
    cases a <;> rfl
  have scope (s : Nat → Nat) (h : ∀ i, s i < 32 ∨ s i = i+32) (i : Nat) :
      ∀ j, put s i (i+32) j < 32 ∨ put s i (i+32) j = j+32 := by
    intro j
    by_cases eq : j = i
    · subst j; simp [put]
    · simpa [put, eq] using h j
  have update (s : Nat → Nat) (h : ∀ i, s i < 32 ∨ s i = i+32)
      (w : Nat → A) (i : Nat) (x : A) :
      put w (i+32) x ∘ put s i (i+32) = put (w ∘ s) i x := by
    funext j
    by_cases eq : j=i
    · subst j; simp [put]
    · have ne : s j ≠ i+32 := by rcases h j with h | h <;> omega
      simp [put,eq,ne]
  induction p generalizing s w with
  | eq a b => simp only [renameFormula, mapFormula, MLEST.Formula.eval, atom]
  | mem k a b => simp only [renameFormula, mapFormula, MLEST.Formula.eval, atom]
  | neg p ih => exact not_congr (ih s hs w)
  | conj p q hp hq => exact and_congr (hp s hs w) (hq s hs w)
  | disj p q hp hq => exact or_congr (hp s hs w) (hq s hs w)
  | impl p q hp hq => exact imp_congr (hp s hs w) (hq s hs w)
  | iff p q hp hq => exact iff_congr (hp s hs w) (hq s hs w)
  | all i p ih =>
    apply forall_congr'
    intro x
    simpa only [update s hs w i x] using ih _ (scope s hs i) (put w (i+32) x)
  | ex i p ih =>
    apply exists_congr
    intro x
    simpa only [update s hs w i x] using ih _ (scope s hs i) (put w (i+32) x)

def BinaryRead (m : Membership A) (t : Nat → A) (p : F) (x y : A) : Prop :=
  (mapFormula t p).eval m (fun i => if i=0 then x else y)

def Replacement (m : Membership A) : Prop :=
  ∀ (p : F), p.belowLevel 2 → ∀ (t : Nat → A) (a : A),
    (∀ x, m 1 x a → ∃ y, BinaryRead m t p x y ∧
      ∀ z, BinaryRead m t p x z → z=y) →
    ∃ b, ∀ y, m 1 y b ↔ ∃ x, m 1 x a ∧ BinaryRead m t p x y

theorem replacement_eval {A : Type} (m : Membership A) (t : Nat → A) (p : F) (e : Nat → A) :
    (mapFormula t (replacement p)).eval m e ↔
      ∀ a, (∀ x, m 1 x a → ∃ y, BinaryRead m t p x y ∧
        ∀ z, BinaryRead m t p x z → z=y) →
      ∃ b, ∀ y, m 1 y b ↔ ∃ x, m 1 x a ∧ BinaryRead m t p x y := by
  have read (y : Nat) (hy : y < 32) (w : Nat → A) :
      (mapFormula t (renameFormula (binarySlots 10 y) p)).eval m w ↔
        BinaryRead m t p (w 10) (w y) := by
    have hs (i : Nat) : binarySlots 10 y i < 32 ∨ binarySlots 10 y i = i+32 := by
      left
      unfold binarySlots
      split <;> omega
    refine (rename_eval m t p _ hs w).trans ?_
    unfold BinaryRead
    suffices eq : w ∘ binarySlots 10 y = (fun i => if i=0 then w 10 else w y) by rw [eq]
    funext i
    by_cases h : i=0 <;> simp [binarySlots, h, Function.comp_def]
  simp only [replacement, mapFormula, MLEST.Formula.eval, mapTerm, MLEST.Term.eval,
    read 11 (by decide), read 12 (by decide), put, Nat.reduceEqDiff, ite_true, ite_false]

theorem replacement_fidelity {A : Type} [Nonempty A] [L.Structure A] :
    (∀ p : F, p.belowLevel 2 → A ⊨ sentence (replacement p)) ↔ Replacement (membershipOf A) := by
  constructor
  · intro h p hp t a
    let x : A := Classical.choice inferInstance
    exact (replacement_eval _ t p (fun _ => x)).mp ((sentence_realize _).mp (h p hp) t x) a
  · intro h p hp
    exact (sentence_realize _).mpr fun t a =>
      (replacement_eval _ t p (fun _ => a)).mpr (h p hp t)

/-- Interpretation of the finite axiom list in the active membership relation. -/
structure FixedLaws (m : Membership A) : Prop where
  ext : ∀ a b, (∀ x, m 1 x a ↔ m 1 x b) → a=b
  empty : ∃ a, ∀ x, ¬ m 1 x a
  pair : ∀ a b, ∃ c, ∀ x, m 1 x c ↔ x=a ∨ x=b
  union : ∀ a, ∃ b, ∀ x, m 1 x b ↔ ∃ y, m 1 x y ∧ m 1 y a
  power : ∀ a, ∃ b, ∀ x, m 1 x b ↔ (∀ y, m 1 y x → m 1 y a)
  infinite : ∃ a, (∃ b, m 1 b a ∧ ∀ x, ¬ m 1 x b) ∧
    (∀ b, m 1 b a → ∃ c, m 1 c a ∧ ∀ x, m 1 x c ↔ m 1 x b ∨ x=b)
  regular : ∀ a, (∃ x, m 1 x a) → ∃ x, m 1 x a ∧ ∀ y, m 1 y a → ¬m 1 y x
  choose : ∀ a, ((∀ b, m 1 b a → ∃ x, m 1 x b) ∧
      (∀ b c, m 1 b a ∧ (m 1 c a ∧ b ≠ c) → ∀ x, m 1 x b → ¬m 1 x c)) →
    ∃ d, ∀ b, m 1 b a → ∃ x, m 1 x b ∧ (m 1 x d ∧
      ∀ y, m 1 y b ∧ m 1 y d → y=x)

theorem fixed_fidelity {A : Type} [Nonempty A] [L.Structure A] :
    (∀ p ∈ fixedAxioms, A ⊨ sentence p) ↔ FixedLaws (membershipOf A) := by
  let w : Nat → A := fun _ => Classical.choice inferInstance
  have reads (p : F) (P : Prop)
      (H : ∀ (t e : Nat → A), (mapFormula t p).eval (membershipOf A) e ↔ P) :
      (A ⊨ sentence p) ↔ P := by
    rw [sentence_realize]
    exact ⟨fun h => (H w w).mp (h w (w 0)), fun h t a => (H t (fun _ => a)).mpr h⟩
  have ext := reads extensionality _ (by intros; simp only [extensionality, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have emp := reads emptySet _ (by intros; simp only [emptySet, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have pair := reads pairing _ (by intros; simp only [pairing, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have uni := reads unionSet _ (by intros; simp only [unionSet, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have pow := reads powerSet _ (by intros; simp only [powerSet, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have inf := reads infinity _ (by intros; simp only [infinity, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have reg := reads foundation _ (by intros; simp only [foundation, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  have ch := reads choice _ (by intros; simp only [choice, mapFormula, mapTerm, MLEST.Formula.eval, MLEST.Term.eval, put, Nat.reduceEqDiff, ite_true, ite_false] <;> rfl)
  simp only [fixedAxioms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    ext, emp, pair, uni, pow, inf, reg, ch]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩,
    fun ⟨a,b,c,d,e,f,g,h⟩ => ⟨a,b,c,d,e,f,g,h⟩⟩

theorem theory_fidelity {A : Type} [Nonempty A] [L.Structure A] :
    (∀ s ∈ theory, A ⊨ s) ↔
      FixedLaws (membershipOf A) ∧ Separation (membershipOf A) ∧ Replacement (membershipOf A) := by
  constructor
  · intro h
    exact ⟨fixed_fidelity.mp (fun p hp => h _ (Or.inl (Or.inl ⟨p,hp,rfl⟩))),
      separation_fidelity.mp (fun p hp => h _ (Or.inl (Or.inr ⟨p,hp,rfl⟩))),
      replacement_fidelity.mp (fun p hp => h _ (Or.inr ⟨p,hp,rfl⟩))⟩
  · rintro ⟨hf,hs,hr⟩ s ((⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩) | ⟨p,hp,rfl⟩)
    · exact fixed_fidelity.mpr hf p hp
    · exact separation_fidelity.mpr hs p hp
    · exact replacement_fidelity.mpr hr p hp

end MLEST.Feferman.ZFCReference
