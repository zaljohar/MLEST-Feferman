import HUReplacementTransfer
import HUAdditionalLawsAssembly
import MLEST.HUInfinity.Assembly
import MLEST.HUInfinity.SheafTopos

noncomputable section
namespace MLEST.HUInfinity.ReplacementAssembly
open MLEST.Reference MLEST.Feferman MLEST.CompositionArithmetic
open MLEST.Reference.FinalExpanded MLEST.Reference.FinalArithmetic
open MLEST.HUInfinity.ReplacementSyntax

variable {A : Type} {m : Membership A}

/-- An ambient formula for hereditary uniformity of variable i. -/
def huGuard (A : Type) (i : Nat) : Formula A :=
  let a := Term.var i
  let t := Term.var (i + 1)
  let x := Term.var (i + 2)
  let y := Term.var (i + 3)
  .ex (i + 1) (.conj (.mem 1 a t)
    (.conj (.all (i + 2) (.all (i + 3)
      (.impl (.mem 1 x y) (.impl (.mem 1 y t) (.mem 1 x t)))))
      (.all (i + 2) (.impl (.mem 1 x t)
        (.all (i + 3) (.iff (.mem 1 y x) (.mem 2 y x)))))))

theorem huGuard_below (i : Nat) : (huGuard A i).belowLevel 3 := by
  simp [huGuard, Formula.belowLevel]

theorem huGuard_eval (i : Nat) (e : Nat → A) :
    (huGuard A i).eval m e ↔ HU m (e i) := by
  simp [huGuard, Formula.eval, Term.eval, put, HU, Trans, U]


open Classical in
theorem huReplacement_named_iff [Nonempty A] [Nonempty (HUObject m)] (t : Names → A) :
    HUFullReplacement m ↔ ∀ p : Formula Nat, p.belowLevel 2 → ∀ x : A,
      (mapFormula t (guardedClosure (huGuard Names) 2 (openReplacement p))).sat m x := by
  have correct (i : Nat) (e : Nat → A) :
      (mapFormula t (huGuard Names i)).eval m e ↔ HU m (e i) :=
    huGuard_eval i e
  have equiv (p : Formula Nat) :=
    guardedClosure_iff (huGuard Names) t 2 correct (openReplacement p)
  have internal :
      HUFullReplacement m ↔ ∀ p : Formula (HUObject m), p.belowLevel 2 →
        ReplacementInstance (internalHUMembership m) p := by
    constructor
    · intro h p hp X
      exact h X p hp
    · intro h X p hp
      exact h p hp X
  rw [internal, ← all_openReplacement_iff]
  exact ⟨fun h p hp => (equiv p).mpr (h p hp), fun h p hp => (equiv p).mp (h p hp)⟩

def replacementLaws : Set (Formula Names) :=
  {p | ∃ q : Formula Nat, q.belowLevel 2 ∧
    p = guardedClosure (huGuard Names) 2 (openReplacement q)}

theorem replacementLaws_low (p : Formula Names) (h : p ∈ replacementLaws) : p.belowLevel 3 := by
  obtain ⟨q, _, rfl⟩ := h
  exact guardedClosure_low _ 2 3 huGuard_below (by decide) _

/-- Preserve Replacement and the HU NNO on the same all-grade model. -/
theorem unlimited_with_hu_replacement [Nonempty A] [Countable A] (T : TwoLevelTheory m)
    (choice : ChoiceAt m 2) (N : HasHUNNO m) (replacement : HUFullReplacement m) :
    ∃ (B : Type) (_ : Nonempty B) (m' : Membership B),
      UnlimitedTheory m' ∧ HasHUNNO m' ∧ HUFullReplacement m' ∧ HUFullSeparation m' := by
  obtain ⟨t, base⟩ := allLaws_valid T
  let extra := replacementLaws ∪ ({nnoLaw} : Set (Formula Names))
  have low (p : Formula Names) (hp : p ∈ extra) : p.belowLevel 3 := by
    rcases hp with h | h
    · exact replacementLaws_low p h
    · obtain rfl : p = nnoLaw := h
      exact nnoLaw_low
  letI : Nonempty (HUObject m) := by
    obtain ⟨n, z, s, hn, _⟩ := N
    exact ⟨⟨n, hn⟩⟩
  have valid : NamedValid m t (allLaws ∪ extra) := by
    intro p hp x
    rcases hp with h | h
    · exact base p h x
    · rcases h with h | h
      · obtain ⟨q, hq, rfl⟩ := h
        exact (huReplacement_named_iff t).mp replacement q hq x
      · obtain rfl : p = nnoLaw := h
        exact (nnoLaw_correct m t (fun _ => x)).mpr N
  obtain ⟨B, hB, m', t', U, laws⟩ :=
    unlimited_preserving_twoLevel_laws T choice low t valid
  letI : Nonempty B := hB
  have N' : HasHUNNO m' := (nnoLaw_correct m' t' (fun _ => Classical.choice hB)).mp
    (laws nnoLaw (Or.inr rfl) (Classical.choice hB))
  letI : Nonempty (HUObject m') := by
    obtain ⟨n, z, s, hn, _⟩ := N'
    exact ⟨⟨n, hn⟩⟩
  have R' : HUFullReplacement m' := (huReplacement_named_iff t').mpr
    (fun p hp x => laws _ (Or.inl ⟨p, hp, rfl⟩) x)
  exact ⟨B, hB, m', U, N', R', hu_full_replacement_implies_separation
    (U.1.1.levels 2 le_rfl) R'⟩

end MLEST.HUInfinity.ReplacementAssembly
