import MLEST.HUInfinity.ERReadout
import MLEST.HUInfinity.Hereditary

namespace MLEST.HUInfinity.ER
open MLEST.Reference MLEST.CompositionArithmetic
variable {A : Type} [Nonempty A] {m : Membership A} {names : Nat → A}

/-- The HU domain of an upper stage is definable in the marked auxiliary
language using its first membership and the fixed-point relation. -/
def markedHUFormula {P : Type} (upper : P) (i : Nat) : Formula P :=
  let a := Term.var i
  let t := Term.var (i + 1)
  let x := Term.var (i + 2)
  let y := Term.var (i + 3)
  let stage := Term.par upper
  .conj (.mem 5 stage a) (.ex (i+1)
    (.conj (.mem 5 stage t) (.conj (.mem 7 a t)
      (.conj (.all (i+2) (.all (i+3) (.impl
        (.conj (.mem 5 stage x) (.conj (.mem 5 stage y)
          (.conj (.mem 7 x y) (.mem 7 y t)))) (.mem 7 x t))))
        (.all (i+2) (.impl (.conj (.mem 5 stage x) (.mem 7 x t)) (.mem 0 x x)))))))

theorem markedHUFormula_eval {B : Type} (r : Membership B) (j : B ≃ B)
    (upper : B) (e : Nat → B) (i : Nat) :
    (markedHUFormula upper i).eval (shiftMarked r j) e ↔
      r 5 upper (e i) ∧ ∃ t, r 5 upper t ∧ r 7 (e i) t ∧
        (∀ x y, r 5 upper x ∧ r 5 upper y ∧ r 7 x y ∧ r 7 y t → r 7 x t) ∧
        ∀ x, r 5 upper x ∧ r 7 x t → j x = x := by
  simp [markedHUFormula, Formula.eval, Term.eval, put, shiftMarked]

namespace CountableDiagram

theorem frame_uniform_iff_marked_fixed (D : CountableDiagram m names)
    (Laws : ReadoutLaws m) (a : D.Upper) :
    U (D.frame Laws).membership 2 a ↔ D.j a.val = a.val := by
  rw [(D.frame Laws).uniform_iff_fixed]
  constructor
  · intro h
    exact (congrArg Subtype.val h).symm
  · intro h
    exact Subtype.ext h.symm

theorem frame_hu_iff_marked_formula (D : CountableDiagram m names)
    (Laws : ReadoutLaws m) (e : Nat → D.B) (i : Nat) (ha : D.r 5 (D.c 0) (e i)) :
    HU (D.frame Laws).membership ⟨e i, ha⟩ ↔
      (markedHUFormula (D.c 0) i).eval (shiftMarked D.r D.j) e := by
  rw [markedHUFormula_eval]
  have first (x t : D.Upper) :
      (D.frame Laws).membership 1 x t ↔ D.r 7 x.val t.val := by
    rw [(D.frame Laws).mem1]
    exact and_iff_right rfl
  constructor
  · rintro ⟨t, hat, ht, members⟩
    refine ⟨ha, t.val, t.property, (first _ _).mp hat, ?_, ?_⟩
    · rintro x y ⟨hx, hy, hxy, hyt⟩
      exact (first _ _).mp (ht ⟨x, hx⟩ ⟨y, hy⟩
        ((first _ _).mpr hxy) ((first _ _).mpr hyt))
    · rintro x ⟨hx, hxt⟩
      exact (D.frame_uniform_iff_marked_fixed Laws ⟨x, hx⟩).mp
        (members ⟨x, hx⟩ ((first _ _).mpr hxt))
  · rintro ⟨_, t, ht, hat, trans, members⟩
    refine ⟨⟨t, ht⟩, (first _ _).mpr hat, ?_, ?_⟩
    · intro x y hxy hyt
      exact (first _ _).mpr (trans x.val y.val
        ⟨x.property, y.property, (first _ _).mp hxy, (first _ _).mp hyt⟩)
    · intro x hxt
      exact (D.frame_uniform_iff_marked_fixed Laws x).mpr
        (members x.val ⟨x.property, (first _ _).mp hxt⟩)

abbrev StageHU (D : CountableDiagram m names) (Laws : ReadoutLaws m) :=
  { x : D.Upper // HU (D.frame Laws).membership x }

def stageHUMembership (D : CountableDiagram m names) (Laws : ReadoutLaws m) :
    Membership (D.StageHU Laws) :=
  fun _ x y => (D.frame Laws).membership 2 x.val y.val

theorem stageHU_mem (D : CountableDiagram m names) (Laws : ReadoutLaws m)
    (x y : D.StageHU Laws) (n : Nat) :
    D.stageHUMembership Laws n x y ↔ D.r 7 x.val.val y.val.val := by
  change (D.frame Laws).membership 2 x.val y.val ↔ _
  exact (hu_uniform y.property x.val).symm.trans ((D.frame Laws).mem1 x.val y.val)
    |>.trans (and_iff_right rfl)

def markedStageHUFormula (D : CountableDiagram m names) (Laws : ReadoutLaws m) :
    Formula (D.StageHU Laws) → Formula D.B
  | .eq a b => .eq (mapTerm (fun x => x.val.val) a) (mapTerm (fun x => x.val.val) b)
  | .mem _ a b => .mem 7 (mapTerm (fun x => x.val.val) a) (mapTerm (fun x => x.val.val) b)
  | .neg p => .neg (markedStageHUFormula D Laws p)
  | .conj p q => .conj (markedStageHUFormula D Laws p) (markedStageHUFormula D Laws q)
  | .disj p q => .disj (markedStageHUFormula D Laws p) (markedStageHUFormula D Laws q)
  | .impl p q => .impl (markedStageHUFormula D Laws p) (markedStageHUFormula D Laws q)
  | .iff p q => .iff (markedStageHUFormula D Laws p) (markedStageHUFormula D Laws q)
  | .all i p => .all i (.impl (markedHUFormula (D.c 0) i) (markedStageHUFormula D Laws p))
  | .ex i p => .ex i (.conj (markedHUFormula (D.c 0) i) (markedStageHUFormula D Laws p))

private theorem stage_projection_put (D : CountableDiagram m names) (Laws : ReadoutLaws m)
    (e : Nat → D.StageHU Laws) (i : Nat) (x : D.StageHU Laws) :
    (fun k => (put e i x k).val.val) = put (fun k => (e k).val.val) i x.val.val := by
  funext k
  by_cases h : k = i <;> simp [put, h]

private theorem stage_term_read (D : CountableDiagram m names) (Laws : ReadoutLaws m)
    (e : Nat → D.StageHU Laws) (t : Term (D.StageHU Laws)) :
    (mapTerm (fun x => x.val.val) t).eval (fun i => (e i).val.val) = (t.eval e).val.val := by
  cases t <;> rfl

/-- Every first-order HU formula, with arbitrary stage-HU parameters,
has the same truth value in the marked diagram under this interpretation. -/
theorem markedStageHUFormula_eval (D : CountableDiagram m names) (Laws : ReadoutLaws m)
    (p : Formula (D.StageHU Laws)) (e : Nat → D.StageHU Laws) :
    (D.markedStageHUFormula Laws p).eval (shiftMarked D.r D.j) (fun i => (e i).val.val) ↔
      p.eval (D.stageHUMembership Laws) e := by
  induction p generalizing e with
  | eq a b =>
      simp [markedStageHUFormula, Formula.eval, stage_term_read, Subtype.ext_iff]
  | mem n a b =>
      simp [markedStageHUFormula, Formula.eval, stage_term_read, shiftMarked, stageHU_mem]
  | neg p ih => simp [markedStageHUFormula, Formula.eval, ih]
  | conj p q ih₁ ih₂ => simp [markedStageHUFormula, Formula.eval, ih₁, ih₂]
  | disj p q ih₁ ih₂ => simp [markedStageHUFormula, Formula.eval, ih₁, ih₂]
  | impl p q ih₁ ih₂ => simp [markedStageHUFormula, Formula.eval, ih₁, ih₂]
  | iff p q ih₁ ih₂ => simp [markedStageHUFormula, Formula.eval, ih₁, ih₂]
  | all i p ih =>
      simp only [markedStageHUFormula, Formula.eval]
      constructor
      · intro h x
        have hx := (D.frame_hu_iff_marked_formula Laws
          (put (fun k => (e k).val.val) i x.val.val) i (by simpa [put] using x.val.property)).mp
          (show HU (D.frame Laws).membership _ from by simpa [put] using x.property)
        apply (ih (put e i x)).mp
        rw [stage_projection_put]
        exact h x.val.val hx
      · intro h x hx
        have hs : D.r 5 (D.c 0) x := by
          simpa [put] using ((markedHUFormula_eval _ _ _ _ _).mp hx).1
        have hu : HU (D.frame Laws).membership ⟨x, hs⟩ := by
          simpa [put] using (D.frame_hu_iff_marked_formula Laws
            (put (fun k => (e k).val.val) i x) i (by simpa [put] using hs)).mpr hx
        let y : D.StageHU Laws := ⟨⟨x, hs⟩, hu⟩
        exact (stage_projection_put D Laws e i y) ▸ (ih (put e i y)).mpr (h y)
  | ex i p ih =>
      simp only [markedStageHUFormula, Formula.eval]
      constructor
      · rintro ⟨x, hx, h⟩
        have hs : D.r 5 (D.c 0) x := by
          simpa [put] using ((markedHUFormula_eval _ _ _ _ _).mp hx).1
        have hu : HU (D.frame Laws).membership ⟨x, hs⟩ := by
          simpa [put] using (D.frame_hu_iff_marked_formula Laws
            (put (fun k => (e k).val.val) i x) i (by simpa [put] using hs)).mpr hx
        let y : D.StageHU Laws := ⟨⟨x, hs⟩, hu⟩
        refine ⟨y, (ih (put e i y)).mp ?_⟩
        rw [stage_projection_put]
        exact h
      · rintro ⟨x, hx⟩
        have hu := (D.frame_hu_iff_marked_formula Laws
          (put (fun k => (e k).val.val) i x.val.val) i (by simpa [put] using x.val.property)).mp
          (show HU (D.frame Laws).membership _ from by simpa [put] using x.property)
        exact ⟨x.val.val, hu, (stage_projection_put D Laws e i x) ▸ (ih (put e i x)).mpr hx⟩

end CountableDiagram
end MLEST.HUInfinity.ER

#print axioms MLEST.HUInfinity.ER.CountableDiagram.frame_hu_iff_marked_formula

#print axioms MLEST.HUInfinity.ER.CountableDiagram.markedStageHUFormula_eval
