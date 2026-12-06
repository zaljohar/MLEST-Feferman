import MLEST.Feferman.ReferenceConsistency

namespace MLEST.Reference.FinalExpanded.Logic

open FirstOrder FirstOrder.Language

theorem derives_mono {S T : L.Theory} (inclusion : S ⊆ T)
    {α : Type} {Γ : List (L.Formula α)} {p : L.Formula α}
    (h : Derives S α Γ p) : Derives T α Γ p := by
  induction h with
  | hyp hp => exact .hyp hp
  | ax s hs => exact .ax s (inclusion hs)
  | impI _ ih => exact .impI ih
  | impE _ _ ih₁ ih₂ => exact .impE ih₁ ih₂
  | botE _ ih => exact .botE ih
  | classicalRule _ ih => exact .classicalRule ih
  | allI _ ih => exact .allI ih
  | allE x _ ih => exact .allE x ih
  | freshE _ ih => exact .freshE ih
  | eqRefl x => exact .eqRefl x
  | eqSubst x y q _ _ ih₁ ih₂ => exact .eqSubst x y q ih₁ ih₂

theorem finite_support {T : L.Theory} {α : Type} {Γ : List (L.Formula α)}
    {p : L.Formula α} (h : Derives T α Γ p) :
    ∃ S : List L.Sentence, (∀ s ∈ S, s ∈ T) ∧
      Derives {s | s ∈ S} α Γ p := by
  induction h with
  | hyp hp => exact ⟨[], by simp, .hyp hp⟩
  | ax s hs => exact ⟨[s], by simpa, .ax s (by simp)⟩
  | impI _ ih => obtain ⟨S,hS,d⟩ := ih; exact ⟨S,hS,.impI d⟩
  | impE _ _ ih₁ ih₂ =>
    obtain ⟨S,hS,d⟩ := ih₁
    obtain ⟨R,hR,e⟩ := ih₂
    exact ⟨S++R,fun x hx => (List.mem_append.mp hx).elim (hS x) (hR x),
      .impE (derives_mono (fun _ hx => List.mem_append.mpr (Or.inl hx)) d)
        (derives_mono (fun _ hx => List.mem_append.mpr (Or.inr hx)) e)⟩
  | botE _ ih => obtain ⟨S,hS,d⟩ := ih; exact ⟨S,hS,.botE d⟩
  | classicalRule _ ih => obtain ⟨S,hS,d⟩ := ih; exact ⟨S,hS,.classicalRule d⟩
  | allI _ ih => obtain ⟨S,hS,d⟩ := ih; exact ⟨S,hS,.allI d⟩
  | allE x _ ih => obtain ⟨S,hS,d⟩ := ih; exact ⟨S,hS,.allE x d⟩
  | freshE _ ih => obtain ⟨S,hS,d⟩ := ih; exact ⟨S,hS,.freshE d⟩
  | eqRefl x => exact ⟨[], by simp, .eqRefl x⟩
  | eqSubst x y q _ _ ih₁ ih₂ =>
    obtain ⟨S,hS,d⟩ := ih₁
    obtain ⟨R,hR,e⟩ := ih₂
    exact ⟨S++R,fun x hx => (List.mem_append.mp hx).elim (hS x) (hR x),
      .eqSubst x y q (derives_mono (fun _ hx => List.mem_append.mpr (Or.inl hx)) d)
        (derives_mono (fun _ hx => List.mem_append.mpr (Or.inr hx)) e)⟩

theorem consistent_iff_finite (T : L.Theory) :
    (¬ Derives T Empty [] (⊥ : L.Formula Empty)) ↔
      ∀ S : List L.Sentence, (∀ s ∈ S, s ∈ T) →
        ¬ Derives {s | s ∈ S} Empty [] (⊥ : L.Formula Empty) := by
  constructor
  · intro h S hs d
    exact h (derives_mono (fun s hmem => hs s hmem) d)
  · intro h d
    obtain ⟨S,hs,d'⟩ := finite_support d
    exact h S hs d'

end MLEST.Reference.FinalExpanded.Logic
