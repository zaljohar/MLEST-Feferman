import MLEST.Feferman.FiniteProofSupport

namespace MLEST.Feferman

open MLEST.Reference MLEST.Reference.FinalExpanded
open MLEST.Reference.FinalArithmetic
open FirstOrder FirstOrder.Language

private theorem target_eventually_allowed (c : Code Nat) (h : c.target) :
    ∃ k, ∀ d, k ≤ d → c.allowed d := by
  cases c with
  | ext n | uv n | up n | uc n => exact ⟨n,fun _ hd => ⟨h,hd⟩⟩
  | comp n p | uniform n p => exact ⟨n,fun _ hd => ⟨h.1,hd,h.2⟩⟩
  | ind p => exact ⟨0,fun _ _ => h⟩
  | univ | finite _ _ => exact False.elim h

private theorem stage_sentence {s : L.Sentence} (hs : s ∈ unlimitedReferenceTheory) :
    ∃ k, ∀ d, 2 ≤ d → k ≤ d → ∀ S : StrengthenedStage d,
      letI := S.old.stage.inhabited
      letI := structureOf S.old.stage.m
      S.old.stage.A ⊨ s := by
  rcases hs with ((⟨c,hc,rfl⟩ | ⟨l,rfl⟩) | ⟨ps,hps,rfl⟩) |
    (⟨r,hr,p,hp,rfl⟩ | ⟨r,hr,rfl⟩)
  · obtain ⟨k,H⟩ := target_eventually_allowed c hc
    refine ⟨k,fun d _ hd S => ?_⟩
    letI := S.old.stage.inhabited
    letI := structureOf S.old.stage.m
    apply (closeF_realize _).mpr
    have core : Core (membershipOf S.old.stage.A) d := by
      rw [membership_structure]
      exact coreOf S.old.stage
    exact core_valid core c (H d hd)
  · refine ⟨2,fun d hd _ S => ?_⟩
    letI := S.old.stage.inhabited
    letI := structureOf S.old.stage.m
    apply (closeF_realize _).mpr
    intro w
    apply (finiteF_realize 1 l w).mpr
    rw [membership_structure]
    let t := l.map (w ∘ prm)
    exact S.old.stage.finiteSets 1 le_rfl (by omega) {x | x ∈ t} ⟨t,fun _ h => h⟩
  · refine ⟨2,fun _ _ _ S => ?_⟩
    letI := S.old.stage.inhabited
    letI := structureOf S.old.stage.m
    apply (realize_exclosure _).mpr
    let x := Classical.choice S.old.stage.inhabited
    let w : Names ⊕ Nat → S.old.stage.A := Sum.elim S.old.names (fun _ => x)
    refine ⟨w,(unary_realize _ _ _).mpr ?_⟩
    rw [membership_structure]
    exact conjunction_valid _ _ _ (fun p hp => S.old.valid p (hps p hp)) x
  · refine ⟨r,fun _ _ hd S => ?_⟩
    letI := S.old.stage.inhabited
    letI := structureOf S.old.stage.m
    apply (auxValid_iff_sentence _).mp
    rw [membership_structure]
    exact (fixedClosedLaw_valid _ r p).mpr fun t =>
      S.fcc r hr hd _ ((fixedAt_map t r p).mpr hp)
  · refine ⟨r,fun _ _ hd S => ?_⟩
    letI := S.old.stage.inhabited
    letI := structureOf S.old.stage.m
    apply (auxValid_iff_sentence _).mp
    rw [membership_structure]
    intro x
    exact (choiceLaw_eval _ r Empty.elim (fun _ => x)).mpr (S.rc r hr hd)

theorem finite_fragment_depth (T : List L.Sentence) (hT : ∀ s ∈ T, s ∈ unlimitedReferenceTheory) :
    ∃ k, ∀ d, 2 ≤ d → k ≤ d → ∀ S : StrengthenedStage d,
      letI := S.old.stage.inhabited
      letI := structureOf S.old.stage.m
      ∀ s ∈ T, S.old.stage.A ⊨ s := by
  induction T with
  | nil => exact ⟨2,fun _ _ _ _ _ h => False.elim (List.not_mem_nil h)⟩
  | cons s T ih =>
    obtain ⟨k,hk⟩ := stage_sentence (hT s (List.mem_cons_self ..))
    obtain ⟨j,hj⟩ := ih (fun p hp => hT p (List.mem_cons_of_mem _ hp))
    refine ⟨max k j,fun d hd h S p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hk d hd (le_trans (le_max_left ..) h) S
    · exact hj d hd (le_trans (le_max_right ..) h) S p hp

theorem consistent_from_finite_stages (stages : ∀ i : Nat, Nonempty (StrengthenedStage (i+2))) :
    UnlimitedReferenceConsistent := by
  apply (Logic.consistent_iff_finite _).mpr
  intro T hT der
  obtain ⟨k,hk⟩ := finite_fragment_depth T hT
  obtain ⟨S⟩ := stages k
  letI := S.old.stage.inhabited
  letI := structureOf S.old.stage.m
  have h := Logic.derives_sound (hk (k+2) (by omega) (by omega) S) der
    (Empty.elim : Empty → S.old.stage.A) (fun _ h => False.elim (List.not_mem_nil h))
  exact Formula.realize_bot.mp h

/-- A syntactic consistency proof using a single finite-depth stage
for the axioms of the putative derivation. The final ultraproduct is
unnecessary for this proof. -/
theorem unlimited_reference_consistent_via_finite_stages : UnlimitedReferenceConsistent := by
  obtain ⟨A,hA,hCount,m,H,HC⟩ := two_level_exists_with_choice
  letI := hA
  letI := hCount
  obtain ⟨t,ht⟩ := allLaws_valid H
  let base : StrengthenedStage 2 :=
    { old := ⟨H.toStage,t,ht⟩
      fcc := by
        intro r hr hr'
        have eq : r=2 := by omega
        subst r
        exact fun p hp => H.fixedComp p ((fixedAt_two p).mp hp)
      rc := by
        intro r hr hr'
        have eq : r=2 := by omega
        subst r
        exact HC }
  exact consistent_from_finite_stages (all_strengthened_stages base)

end MLEST.Feferman
