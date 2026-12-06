import MLEST.Feferman.FiniteStageConsistency
import MLEST.Feferman.ZFCReference
import MLEST.Feferman.BitFrames

namespace MLEST.Reference.FinalExpanded.Logic
open FirstOrder FirstOrder.Language

private instance : Encodable (Σ n, Rel n) :=
  Encodable.ofLeftInverse
    (fun a => match a with | ⟨_, .mem n⟩ => n)
    (fun n => ⟨2, .mem n⟩)
    (by rintro ⟨_, a⟩; cases a; rfl)

private instance : Encodable (Σ n, L.Functions n) :=
  ⟨fun a => a.2.elim, fun _ => none, fun a => a.2.elim⟩

/-- An explicit reversible numerical encoding of the repository's formulas. -/
@[instance_reducible] def formulaEncoding (α : Type) [Encodable α] : Encodable (L.Formula α) :=
  letI := MLEST.Feferman.BitFrames.listEncoding
    ((Σ k, L.Term (α ⊕ Fin k)) ⊕ ((Σ n, L.Relations n) ⊕ Nat))
  Encodable.ofLeftInjection
    (fun p => (⟨0,p⟩ : Σ n, L.BoundedFormula α n).2.listEncode)
    (fun l => (BoundedFormula.encoding.decode l).bind fun p =>
      if h : p.1 = 0 then some (cast (congrArg (L.BoundedFormula α) h) p.2) else none)
    (by
      intro p
      have h := BoundedFormula.encoding.decode_encode (⟨0,p⟩ : Σ n, L.BoundedFormula α n)
      change BoundedFormula.encoding.decode p.listEncode = some ⟨0,p⟩ at h
      rw [h]
      rfl)

def formulaNumber {α : Type} [Encodable α] (p : L.Formula α) : Nat :=
  @Encodable.encode _ (formulaEncoding α) p

def readFormula (α : Type) [Encodable α] (n : Nat) : Option (L.Formula α) :=
  @Encodable.decode _ (formulaEncoding α) n

theorem readFormula_number {α : Type} [Encodable α] (p : L.Formula α) :
    readFormula α (formulaNumber p) = some p :=
  @Encodable.encodek _ (formulaEncoding α) p

def proofNode (tag : Nat) (fields : List Nat) : Nat := MLEST.Feferman.BitFrames.encode (tag :: fields)

/-- Numerical proof certificates. The target judgment supplies the context
and conclusion. A node stores the premise codes and any annotations that
cannot be read from that judgment. -/
inductive Coded (T : L.Theory) :
    (α : Type) → [Encodable α] → List (L.Formula α) → L.Formula α → Nat → Prop where
  | hyp {α} [Encodable α] {Γ p} : p ∈ Γ → Coded T α Γ p (proofNode 0 [])
  | ax {α} [Encodable α] {Γ} (s : L.Sentence) :
      s ∈ T → Coded T α Γ (s.relabel Empty.elim) (proofNode 1 [formulaNumber s])
  | impI {α} [Encodable α] {Γ p q n} :
      Coded T α (p :: Γ) q n → Coded T α Γ (p.imp q) (proofNode 2 [n])
  | impE {α} [Encodable α] {Γ p q n k} :
      Coded T α Γ (p.imp q) n → Coded T α Γ p k →
      Coded T α Γ q (proofNode 3 [formulaNumber p,n,k])
  | botE {α} [Encodable α] {Γ p n} :
      Coded T α Γ ⊥ n → Coded T α Γ p (proofNode 4 [n])
  | classicalRule {α} [Encodable α] {Γ p n} :
      Coded T α (p.not :: Γ) ⊥ n → Coded T α Γ p (proofNode 5 [n])
  | allI {α} [Encodable α] {Γ p n} :
      Coded T (α ⊕ Unit) (Γ.map (fun q => q.relabel Sum.inl)) p n →
      Coded T α Γ (Formula.iAlls Unit p) (proofNode 6 [formulaNumber p,n])
  | allE {α} [Encodable α] {Γ} {p : L.Formula (α ⊕ Unit)} {n} (x : α) :
      Coded T α Γ (Formula.iAlls Unit p) n →
      Coded T α Γ (p.relabel (Sum.elim id (fun _ => x)))
        (proofNode 7 [formulaNumber p,Encodable.encode x,n])
  | freshE {α} [Encodable α] {Γ p n} :
      Coded T (α ⊕ Unit) (Γ.map (fun q => q.relabel Sum.inl)) (p.relabel Sum.inl) n →
      Coded T α Γ p (proofNode 8 [n])
  | eqRefl {α} [Encodable α] {Γ} (x : α) :
      Coded T α Γ (atomEq x x) (proofNode 9 [Encodable.encode x])
  | eqSubst {α} [Encodable α] {Γ n k} (x y : α) (p : L.Formula (α ⊕ Unit)) :
      Coded T α Γ (atomEq x y) n →
      Coded T α Γ (p.relabel (Sum.elim id (fun _ => x))) k →
      Coded T α Γ (p.relabel (Sum.elim id (fun _ => y)))
        (proofNode 10 [Encodable.encode x,Encodable.encode y,formulaNumber p,n,k])

theorem Coded.derives {T : L.Theory} {α : Type} [Encodable α]
    {Γ : List (L.Formula α)} {p : L.Formula α} {n : Nat} (h : Coded T α Γ p n) :
    Derives T α Γ p := by
  induction h with
  | hyp hp => exact .hyp hp
  | ax s hs => exact .ax s hs
  | impI _ ih => exact .impI ih
  | impE _ _ ih jh => exact .impE ih jh
  | botE _ ih => exact .botE ih
  | classicalRule _ ih => exact .classicalRule ih
  | allI _ ih => exact .allI ih
  | allE x _ ih => exact .allE x ih
  | freshE _ ih => exact .freshE ih
  | eqRefl x => exact .eqRefl x
  | eqSubst x y p _ _ ih jh => exact .eqSubst x y p ih jh

theorem Derives.hasCode {T : L.Theory} {α : Type}
    {Γ : List (L.Formula α)} {p : L.Formula α} (h : Derives T α Γ p) :
    ∀ [Encodable α], ∃ n, Coded T α Γ p n := by
  induction h with
  | hyp hp => intro; exact ⟨_, .hyp hp⟩
  | ax s hs => intro; exact ⟨_, .ax s hs⟩
  | impI _ ih => intro; obtain ⟨_, hp⟩ := ih; exact ⟨_, .impI hp⟩
  | impE _ _ ih jh => intro; obtain ⟨_, hp⟩ := ih; obtain ⟨_, hq⟩ := jh; exact ⟨_, .impE hp hq⟩
  | botE _ ih => intro; obtain ⟨_, hp⟩ := ih; exact ⟨_, .botE hp⟩
  | classicalRule _ ih => intro; obtain ⟨_, hp⟩ := ih; exact ⟨_, .classicalRule hp⟩
  | allI _ ih => intro; obtain ⟨_, hp⟩ := ih; exact ⟨_, .allI hp⟩
  | allE x _ ih => intro; obtain ⟨_, hp⟩ := ih; exact ⟨_, .allE x hp⟩
  | freshE _ ih => intro; obtain ⟨_, hp⟩ := ih; exact ⟨_, .freshE hp⟩
  | eqRefl x => intro; exact ⟨_, .eqRefl x⟩
  | eqSubst x y p _ _ ih jh =>
    intro
    obtain ⟨_, hp⟩ := ih
    obtain ⟨_, hq⟩ := jh
    exact ⟨_, .eqSubst x y p hp hq⟩

def NoContradictionCode (T : L.Theory) : Prop := ∀ n, ¬ Coded T Empty [] ⊥ n

theorem noContradictionCode_iff (T : L.Theory) :
    NoContradictionCode T ↔ ¬ Derives T Empty [] ⊥ := by
  constructor
  · intro no h
    obtain ⟨n, code⟩ := h.hasCode
    exact no n code
  · exact fun no _ code => no code.derives

def quantifyOne {α : Type} (p : L.Formula (α ⊕ Unit)) : L.Formula α :=
  (BoundedFormula.relabel (Sum.map id (fun _ : Unit => (0 : Fin 1))) p).alls

theorem quantifyOne_eq {α : Type} (p : L.Formula (α ⊕ Unit)) :
    quantifyOne p = Formula.iAlls Unit p := by
  have eqFor (n : Nat) (e : Unit ≃ Fin n) :
      quantifyOne p = (BoundedFormula.relabel (Sum.map id e) p).alls := by
    have eq : n = 1 := by simpa using (Fintype.card_congr e).symm
    subst n
    have funEq : (e : Unit → Fin 1) = fun _ => 0 := by
      funext _
      exact Subsingleton.elim _ _
    unfold quantifyOne
    rw [funEq]
  unfold Formula.iAlls
  apply eqFor

def readProofNode (n : Nat) : Option (Nat × List Nat) :=
  (MLEST.Feferman.BitFrames.decode n).bind fun
    | tag :: fields => some (tag, fields)
    | [] => none

theorem readProofNode_node (tag : Nat) (fields : List Nat) :
    readProofNode (proofNode tag fields) = some (tag,fields) := by
  simp [readProofNode, proofNode, MLEST.Feferman.BitFrames.decode_encode]

/-- Verify a numerical certificate with a bound on proof-tree depth.
The caller supplies the test for numbers of axiom sentences. -/
def check (ax : Nat → Bool) : (fuel : Nat) → (α : Type) → [Encodable α] →
    List (L.Formula α) → L.Formula α → Nat → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, α, enc, Γ, p, n =>
    letI := enc
    let same (u v : L.Formula α) := formulaNumber u == formulaNumber v
    match readProofNode n with
    | some (0, []) => Γ.any (same p)
    | some (1, [s]) =>
      match readFormula Empty s with
      | some f => (formulaNumber f == s) && ax s && same p (f.relabel Empty.elim)
      | none => false
    | some (2, [b]) =>
      match p with
      | .imp u v => check ax fuel α (u :: Γ) v b
      | _ => false
    | some (3, [u,b,c]) =>
      match readFormula α u with
      | some q => check ax fuel α Γ (q.imp p) b && check ax fuel α Γ q c
      | none => false
    | some (4, [b]) => check ax fuel α Γ ⊥ b
    | some (5, [b]) => check ax fuel α (p.not :: Γ) ⊥ b
    | some (6, [u,b]) =>
      match readFormula (α ⊕ Unit) u with
      | some q => same p (quantifyOne q) &&
          check ax fuel (α ⊕ Unit) (Γ.map (fun r => r.relabel Sum.inl)) q b
      | none => false
    | some (7, [u,x,b]) =>
      match readFormula (α ⊕ Unit) u, Encodable.decode₂ α x with
      | some q, some a => same p (q.relabel (Sum.elim id (fun _ => a))) &&
          check ax fuel α Γ (quantifyOne q) b
      | _, _ => false
    | some (8, [b]) => check ax fuel (α ⊕ Unit)
        (Γ.map (fun q => q.relabel Sum.inl)) (p.relabel Sum.inl) b
    | some (9, [x]) =>
      match Encodable.decode₂ α x with
      | some a => same p (atomEq a a)
      | none => false
    | some (10, [x,y,u,b,c]) =>
      match Encodable.decode₂ α x, Encodable.decode₂ α y, readFormula (α ⊕ Unit) u with
      | some a, some z, some q => same p (q.relabel (Sum.elim id (fun _ => z))) &&
          check ax fuel α Γ (atomEq a z) b &&
          check ax fuel α Γ (q.relabel (Sum.elim id (fun _ => a))) c
      | _, _, _ => false
    | _ => false

def numberedTheory (ax : Nat → Bool) : L.Theory := {s | ax (formulaNumber s) = true}

theorem Coded.check_complete {ax : Nat → Bool} {α : Type} [Encodable α]
    {Γ : List (L.Formula α)} {p : L.Formula α} {n : Nat}
    (h : Coded (numberedTheory ax) α Γ p n) :
    ∃ bound, ∀ fuel, bound ≤ fuel → check ax fuel α Γ p n = true := by
  induction h with
  | hyp hp =>
    refine ⟨1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ k =>
      simp only [check, readProofNode_node, List.any_eq_true, beq_iff_eq]
      exact ⟨_, hp, rfl⟩
  | ax s hs =>
    refine ⟨1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ k => simp [check, readProofNode_node, readFormula_number, numberedTheory] at hs ⊢; exact hs
  | impI _ ih | botE _ ih | classicalRule _ ih | allI _ ih | allE _ _ ih | freshE _ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨b+1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ k => simp [check, readProofNode_node, readFormula_number, quantifyOne_eq,
        Encodable.decode₂_encode, hb k (by omega : b ≤ k)]
  | impE _ _ ih jh | eqSubst _ _ _ _ _ ih jh =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, hc⟩ := jh
    refine ⟨max b c + 1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ k => simp [check, readProofNode_node, readFormula_number, Encodable.decode₂_encode,
        hb k (by omega : b ≤ k), hc k (by omega : c ≤ k)]
  | eqRefl x =>
    refine ⟨1, fun fuel hf => ?_⟩
    cases fuel with
    | zero => omega
    | succ k => simp [check, readProofNode_node, Encodable.decode₂_encode]

private theorem number_injective {α : Type} [Encodable α] :
    Function.Injective (formulaNumber : L.Formula α → Nat) := by
  intro p q eq
  simpa only [readFormula_number, Option.some.injEq] using congrArg (readFormula α) eq

theorem check_sound (ax : Nat → Bool) (fuel : Nat) (α : Type) [Encodable α]
    (Γ : List (L.Formula α)) (p : L.Formula α) (n : Nat)
    (h : check ax fuel α Γ p n = true) : Derives (numberedTheory ax) α Γ p := by
  induction fuel generalizing α n with
  | zero => simp [check] at h
  | succ k ih =>
    rw [check] at h
    split at h
    · obtain ⟨q,hq,eq⟩ := List.any_eq_true.mp h
      exact .hyp (number_injective (beq_iff_eq.mp eq) ▸ hq)
    · split at h
      · rename_i s hs
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨num,member⟩,eq⟩ := h
        rw [number_injective eq]
        exact .ax s (show ax (formulaNumber s) = true by rw [num]; exact member)
      · contradiction
    · split at h
      · exact .impI (ih _ _ _ _ h)
      · contradiction
    · split at h
      · simp only [Bool.and_eq_true] at h
        exact .impE (ih _ _ _ _ h.1) (ih _ _ _ _ h.2)
      · contradiction
    · exact .botE (ih _ _ _ _ h)
    · exact .classicalRule (ih _ _ _ _ h)
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [number_injective h.1, quantifyOne_eq]
        exact .allI (ih _ _ _ _ h.2)
      · contradiction
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [number_injective h.1]
        exact .allE _ (quantifyOne_eq _ ▸ ih _ _ _ _ h.2)
      · contradiction
    · exact .freshE (ih _ _ _ _ h)
    · split at h
      · simp only [beq_iff_eq] at h
        rw [number_injective h]
        exact .eqRefl _
      · contradiction
    · split at h
      · simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [number_injective h.1.1]
        exact .eqSubst _ _ _ (ih _ _ _ _ h.1.2) (ih _ _ _ _ h.2)
      · contradiction
    · contradiction

theorem check_iff_derivable (ax : Nat → Bool) (α : Type) [Encodable α]
    (Γ : List (L.Formula α)) (p : L.Formula α) :
    (∃ fuel n, check ax fuel α Γ p n = true) ↔ Derives (numberedTheory ax) α Γ p := by
  constructor
  · rintro ⟨fuel,n,h⟩
    exact check_sound ax fuel α Γ p n h
  · intro h
    obtain ⟨n, code⟩ := h.hasCode
    obtain ⟨b, hb⟩ := code.check_complete
    exact ⟨b,n,hb b le_rfl⟩

def finiteAxiomTest (S : List L.Sentence) (n : Nat) : Bool :=
  (S.map formulaNumber).contains n

theorem numberedTheory_finiteAxiomTest (S : List L.Sentence) :
    numberedTheory (finiteAxiomTest S) = {s | s ∈ S} := by
  ext s
  change (S.map formulaNumber).contains (formulaNumber s) = true ↔ s ∈ S
  rw [List.contains_iff_mem, List.mem_map]
  exact ⟨fun ⟨p,hp,eq⟩ => number_injective eq ▸ hp,fun hs => ⟨s,hs,rfl⟩⟩

/-- Each numerical check uses an executable finite axiom table. An ambient
theory enters only through membership of the finite table's sentences. -/
def HasCheckedProof (T : L.Theory) (p : L.Sentence) : Prop :=
  ∃ (S : List L.Sentence) (fuel number : Nat),
    (∀ s ∈ S, s ∈ T) ∧ check (finiteAxiomTest S) fuel Empty [] p number = true

theorem hasCheckedProof_iff (T : L.Theory) (p : L.Sentence) :
    HasCheckedProof T p ↔ Derives T Empty [] p := by
  constructor
  · rintro ⟨S,fuel,n,hS,accept⟩
    have h := check_sound _ _ _ _ _ _ accept
    rw [numberedTheory_finiteAxiomTest] at h
    exact derives_mono (fun s hs => hS s hs) h
  · intro h
    obtain ⟨S,hS,h⟩ := finite_support h
    rw [← numberedTheory_finiteAxiomTest S] at h
    obtain ⟨fuel,n,h⟩ := (check_iff_derivable (finiteAxiomTest S) Empty [] p).mpr h
    exact ⟨S,fuel,n,hS,h⟩

theorem zfc_consistent_iff_no_checked_proof :
    MLEST.Feferman.ZFCReference.Consistent ↔
      ¬ HasCheckedProof MLEST.Feferman.ZFCReference.theory ⊥ :=
  not_congr (hasCheckedProof_iff _ _).symm

theorem unlimited_consistent_iff_no_checked_proof :
    MLEST.Feferman.UnlimitedReferenceConsistent ↔
      ¬ HasCheckedProof MLEST.Feferman.unlimitedReferenceTheory ⊥ :=
  not_congr (hasCheckedProof_iff _ _).symm

theorem unlimited_no_checked_contradiction :
    ¬ HasCheckedProof MLEST.Feferman.unlimitedReferenceTheory ⊥ :=
  unlimited_consistent_iff_no_checked_proof.mp
    MLEST.Feferman.unlimited_reference_consistent_via_finite_stages

def IsAxiomNumber (T : L.Theory) (n : Nat) : Prop :=
  ∃ s ∈ T, formulaNumber s = n

/-- The certificate, fuel, and supporting axiom table are all numerical.
Only recognition of the ambient theory's axiom numbers remains external. -/
def HasNumericProof (T : L.Theory) (p : Nat) : Prop :=
  ∃ (numbers : List Nat) (fuel n : Nat),
    (∀ j ∈ numbers, IsAxiomNumber T j) ∧
    (readFormula Empty p).any (fun q => check numbers.contains fuel Empty [] q n) = true

theorem numericProof_iff (T : L.Theory) (p : L.Sentence) :
    HasNumericProof T (formulaNumber p) ↔ Derives T Empty [] p := by
  rw [← hasCheckedProof_iff]
  constructor
  · rintro ⟨numbers,fuel,n,h,accept⟩
    simp only [readFormula_number, Option.any_some] at accept
    let decoded := fun j => (readFormula Empty j).getD ⊥
    have read (j : Nat) (hj : j ∈ numbers) : decoded j ∈ T ∧ formulaNumber (decoded j) = j := by
      obtain ⟨s,hs,rfl⟩ := h j hj
      simpa [decoded, readFormula_number] using And.intro hs (rfl : formulaNumber s = formulaNumber s)
    have numbers_eq : (numbers.map decoded).map formulaNumber = numbers := by
      rw [List.map_map]
      calc
        numbers.map (formulaNumber ∘ decoded) = numbers.map id :=
          List.map_congr_left (fun j hj => (read j hj).2)
        _ = numbers := List.map_id _
    refine ⟨numbers.map decoded,fuel,n,?_,?_⟩
    · intro s hs
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hs
      exact (read j hj).1
    · unfold finiteAxiomTest
      simpa only [numbers_eq] using accept
  · rintro ⟨S,fuel,n,hS,accept⟩
    refine ⟨S.map formulaNumber, fuel, n, ?_, ?_⟩
    · intro j hj
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hj
      exact ⟨s,hS s hs,rfl⟩
    · unfold finiteAxiomTest at accept
      simpa only [readFormula_number, Option.any_some] using accept

def NumericConsistency (T : L.Theory) : Prop :=
  ¬ HasNumericProof T (formulaNumber (⊥ : L.Sentence))

theorem zfc_consistency_numeric :
    MLEST.Feferman.ZFCReference.Consistent ↔
      NumericConsistency MLEST.Feferman.ZFCReference.theory :=
  not_congr (numericProof_iff _ _).symm

theorem unlimited_consistency_numeric :
    MLEST.Feferman.UnlimitedReferenceConsistent ↔
      NumericConsistency MLEST.Feferman.unlimitedReferenceTheory :=
  not_congr (numericProof_iff _ _).symm

end MLEST.Reference.FinalExpanded.Logic
