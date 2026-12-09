import MLEST.ShiftCertification
import MLEST.TwoLevelCertification
import MLEST.HUInfinity.Operations

namespace MLEST.HUInfinity
open MLEST.MRPPT MLEST.Feferman
variable {A : Type} {m : Membership A}

abbrev HUObject (m : Membership A) := { x : A // HU m x }

/-- The internal language uses grade two for membership. Its carrier is HU,
so the existing formula evaluator quantifies only over HU objects. -/
def internalHUMembership (m : Membership A) : Membership (HUObject m) :=
  fun _ x y => m 2 x.val y.val

def HUPairSat (m : Membership A) (p : Formula (HUObject m))
    (x y : HUObject m) : Prop :=
  p.eval (internalHUMembership m) (put (fun _ => y) 0 x)

def HUFullSeparation (m : Membership A) : Prop :=
  ∀ (X : HUObject m) (p : Formula (HUObject m)), p.belowLevel 2 →
    ∃ Y : HUObject m, ∀ x : HUObject m,
      m 2 x.val Y.val ↔ m 2 x.val X.val ∧ p.sat (internalHUMembership m) x

def HUFullReplacement (m : Membership A) : Prop :=
  ∀ (X : HUObject m) (p : Formula (HUObject m)), p.belowLevel 2 →
    (∀ x : HUObject m, m 2 x.val X.val → ∃! y, HUPairSat m p x y) →
    ∃ Y : HUObject m, ∀ y : HUObject m,
      m 2 y.val Y.val ↔ ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x y

/-- Collection asks for an HU container of the definable values. -/
def HUBoundedFunctionalRanges (m : Membership A) : Prop :=
  ∀ (X : HUObject m) (p : Formula (HUObject m)), p.belowLevel 2 →
    (∀ x : HUObject m, m 2 x.val X.val → ∃! y, HUPairSat m p x y) →
    ∃ B : HUObject m, ∀ x y : HUObject m,
      m 2 x.val X.val → HUPairSat m p x y → m 2 y.val B.val

theorem hu_replacement_iff_bounded_ranges (sep : HUFullSeparation m) :
    HUFullReplacement m ↔ HUBoundedFunctionalRanges m := by
  constructor
  · intro replacement X p hp functional
    obtain ⟨Y, hY⟩ := replacement X p hp functional
    exact ⟨Y, fun x y hx hxy => (hY y).mpr ⟨x, hx, hxy⟩⟩
  · intro bounded X p hp functional
    obtain ⟨B, hB⟩ := bounded X p hp functional
    let rangeFormula : Formula (HUObject m) :=
      .ex 0 (.conj (.mem 1 (.var 0) (.par X)) p)
    have allowed : rangeFormula.belowLevel 2 := by
      simp [rangeFormula, Formula.belowLevel, hp]
    obtain ⟨Y, hY⟩ := sep B rangeFormula allowed
    refine ⟨Y, fun y => ?_⟩
    have rangeRead :
        rangeFormula.sat (internalHUMembership m) y ↔
          ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x y := by
      simp [rangeFormula, Formula.sat, Formula.eval, Term.eval, put,
        internalHUMembership, HUPairSat]
    constructor
    · intro hy
      exact rangeRead.mp ((hY y).mp hy).2
    · rintro ⟨x, hx, hxy⟩
      exact (hY y).mpr ⟨hB x y hx hxy, rangeRead.mpr ⟨x, hx, hxy⟩⟩

/-- All HU labels have an exact ambient grade-three representation. -/
theorem hu_class_rep3 (T : Theory m) : ∃ c, Rep m 3 c (HU m) := by
  apply comprehend T (by decide)
  unfold HU Trans U
  fo_def

/-- The entire ambient HU class cannot be named by one grade-two
container. The first-membership Russell predicate is admissible at grade two. -/
theorem hu_class_not_rep2 (T : Theory m) : ¬ ∃ c, Rep m 2 c (HU m) := by
  rintro ⟨c, hc⟩
  have L := T.levels 2 le_rfl
  have hC : HU m c := hu_collection L.comp L.uc (fun x hx => (hc x).mp hx)
  obtain ⟨r, hr⟩ := L.comp
    (.conj (.mem 1 (.var 0) (.par c)) (.neg (.mem 1 (.var 0) (.var 0))))
    (by simp [Formula.belowLevel])
  have hr' (x : A) : m 2 x r ↔ m 1 x c ∧ ¬ m 1 x x := hr x
  have hR : HU m r := hu_collection L.comp L.uc
    (fun x hx => hu_member1 hC ((hr' x).mp hx).1)
  have hrc : m 1 r c := (hu_uniform hC r).mpr ((hc r).mpr hR)
  have hrr := (hu_uniform hR r).trans (hr' r)
  tauto

theorem hu_class_not_rep1 (T : Theory m) : ¬ ∃ c, Rep m 1 c (HU m) := by
  rintro ⟨c, hc⟩
  apply hu_class_not_rep2 T
  have L := T.levels 2 le_rfl
  have hC : HU m c := hu_first_collection L.comp L.uc T.ext1
    (fun x hx => (hc x).mp hx)
  exact ⟨c, fun x => (hu_uniform hC x).symm.trans (hc x)⟩

/-- Uniform collection at grade three cannot be used to lower every
grade-three collection of HU labels. -/
theorem not_all_hu_uniform3 (T : Theory m) : ¬ ∀ x, HU m x → U m 3 x := by
  intro h
  obtain ⟨c, hc⟩ := hu_class_rep3 T
  have hC := (T.levels 3 (by decide)).uc c (fun x hx => h x ((hc x).mp hx))
  exact hu_class_not_rep2 T ⟨c, fun x => (hC x).trans (hc x)⟩

/-- Grade-three comprehension lowers to grade two when the elements
themselves are uniform at grade three. The result stays HU at grade two. -/
theorem hu_definable_collection_of_uniform3 (T : Theory m) {P : A → Prop}
    (hP : DefAt m 3 P) (hHU : ∀ x, P x → HU m x) (hU : ∀ x, P x → U m 3 x) :
    ∃ c, HU m c ∧ Rep m 2 c P := by
  obtain ⟨c, hc⟩ := comprehend T (by decide) hP
  have hC := (T.levels 3 (by decide)).uc c (fun x hx => hU x ((hc x).mp hx))
  have hc' : Rep m 2 c P := fun x => (hC x).trans (hc x)
  have L := T.levels 2 le_rfl
  exact ⟨c, hu_collection L.comp L.uc (fun x hx => hHU x ((hc' x).mp hx)), hc'⟩

/-- An ambient formula for hereditary uniformity of variable i. -/
private def huGuard (A : Type) (i : Nat) : Formula A :=
  let a := Term.var i
  let t := Term.var (i + 1)
  let x := Term.var (i + 2)
  let y := Term.var (i + 3)
  .ex (i + 1) (.conj (.mem 1 a t)
    (.conj (.all (i + 2) (.all (i + 3)
      (.impl (.mem 1 x y) (.impl (.mem 1 y t) (.mem 1 x t)))))
      (.all (i + 2) (.impl (.mem 1 x t)
        (.all (i + 3) (.iff (.mem 1 y x) (.mem 2 y x)))))))

private theorem huGuard_below (i : Nat) : (huGuard A i).belowLevel 3 := by
  simp [huGuard, Formula.belowLevel]

private theorem huGuard_eval (i : Nat) (e : Nat → A) :
    (huGuard A i).eval m e ↔ HU m (e i) := by
  simp [huGuard, Formula.eval, Term.eval, put, HU, Trans, U]

private def ambientTerm : Term (HUObject m) → Term A
  | .var i => .var i
  | .par x => .par x.val

private theorem ambientTerm_eval (t : Term (HUObject m)) (e : Nat → HUObject m) :
    (ambientTerm t).eval (fun i => (e i).val) = (t.eval e).val := by
  cases t <;> rfl

/-- Relativize every quantifier to HU and read atomic membership at grade two. -/
def ambientHUFormula : Formula (HUObject m) → Formula A
  | .eq a b => .eq (ambientTerm a) (ambientTerm b)
  | .mem _ a b => .mem 2 (ambientTerm a) (ambientTerm b)
  | .neg p => .neg (ambientHUFormula p)
  | .conj p q => .conj (ambientHUFormula p) (ambientHUFormula q)
  | .disj p q => .disj (ambientHUFormula p) (ambientHUFormula q)
  | .impl p q => .impl (ambientHUFormula p) (ambientHUFormula q)
  | .iff p q => .iff (ambientHUFormula p) (ambientHUFormula q)
  | .all i p => .all i (.impl (huGuard A i) (ambientHUFormula p))
  | .ex i p => .ex i (.conj (huGuard A i) (ambientHUFormula p))

theorem ambientHUFormula_below (p : Formula (HUObject m)) :
    (ambientHUFormula p).belowLevel 3 := by
  induction p <;> simp_all [ambientHUFormula, Formula.belowLevel, huGuard_below]

private theorem ambient_put (e : Nat → HUObject m) (i : Nat) (x : HUObject m) :
    (fun j => (put e i x j).val) = put (fun j => (e j).val) i x.val := by
  funext j
  by_cases h : j = i <;> simp [put, h]

theorem ambientHUFormula_eval (p : Formula (HUObject m)) (e : Nat → HUObject m) :
    (ambientHUFormula p).eval m (fun i => (e i).val) ↔
      p.eval (internalHUMembership m) e := by
  induction p generalizing e with
  | eq a b => simp [ambientHUFormula, Formula.eval, ambientTerm_eval, Subtype.ext_iff]
  | mem i a b => simp [ambientHUFormula, Formula.eval, ambientTerm_eval, internalHUMembership]
  | neg p ih => simp [ambientHUFormula, Formula.eval, ih]
  | conj p q ih₁ ih₂ => simp [ambientHUFormula, Formula.eval, ih₁, ih₂]
  | disj p q ih₁ ih₂ => simp [ambientHUFormula, Formula.eval, ih₁, ih₂]
  | impl p q ih₁ ih₂ => simp [ambientHUFormula, Formula.eval, ih₁, ih₂]
  | iff p q ih₁ ih₂ => simp [ambientHUFormula, Formula.eval, ih₁, ih₂]
  | all i p ih =>
      simp only [ambientHUFormula, Formula.eval, huGuard_eval, put]
      change (∀ x, HU m x → (ambientHUFormula p).eval m
        (put (fun j => (e j).val) i x)) ↔ ∀ x, p.eval (internalHUMembership m) (put e i x)
      constructor
      · intro h x
        apply (ih (put e i x)).mp
        rw [ambient_put]
        exact h x.val x.property
      · intro h x hx
        rw [← ambient_put e i ⟨x, hx⟩]
        exact (ih (put e i ⟨x, hx⟩)).mpr (h ⟨x, hx⟩)
  | ex i p ih =>
      simp only [ambientHUFormula, Formula.eval, huGuard_eval, put]
      change (∃ x, HU m x ∧ (ambientHUFormula p).eval m
        (put (fun j => (e j).val) i x)) ↔ ∃ x, p.eval (internalHUMembership m) (put e i x)
      constructor
      · rintro ⟨x, hx, h⟩
        refine ⟨⟨x, hx⟩, (ih (put e i ⟨x, hx⟩)).mp ?_⟩
        rw [ambient_put]
        exact h
      · rintro ⟨x, h⟩
        refine ⟨x.val, x.property, ?_⟩
        rw [← ambient_put e i x]
        exact (ih (put e i x)).mpr h

/-- A class definable inside HU always has an exact grade-three label.
The guard ensures that all its members are HU. -/
theorem hu_formula_definable3 (p : Formula (HUObject m)) :
    DefAt m 3 (fun x => ∃ hx : HU m x, p.sat (internalHUMembership m) ⟨x, hx⟩) := by
  refine ⟨.conj (huGuard A 0) (ambientHUFormula p),
    ⟨huGuard_below 0, ambientHUFormula_below p⟩, fun x => ?_⟩
  change ((huGuard A 0).eval m (fun _ => x) ∧ (ambientHUFormula p).sat m x) ↔ _
  simp only [huGuard_eval]
  constructor
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (ambientHUFormula_eval p (fun _ => ⟨x, hx⟩)).mp hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, (ambientHUFormula_eval p (fun _ => ⟨x, hx⟩)).mpr hp⟩

private theorem hu_formula_read (p : Formula (HUObject m)) (x : HUObject m) :
    (∃ hx : HU m x.val, p.sat (internalHUMembership m) ⟨x.val, hx⟩) ↔
      p.sat (internalHUMembership m) x := by
  rcases x with ⟨x, hx⟩
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩

/-- Grade-three traces on HU containers suffice for full internal Separation. -/
theorem hu_full_separation_of_traces (T : Theory m)
    (traces : ∀ X c, HU m X → ∃ Y, Rep m 2 Y (fun x => m 2 x X ∧ m 3 x c)) :
    HUFullSeparation m := by
  intro X p _
  obtain ⟨c, hc⟩ := comprehend T (by decide) (hu_formula_definable3 p)
  obtain ⟨Y, hY⟩ := traces X.val c X.property
  have L := T.levels 2 le_rfl
  have hHU : HU m Y := hu_subset L.comp L.uc X.property (fun x hx => ((hY x).mp hx).1)
  exact ⟨⟨Y, hHU⟩, fun x => (hY x.val).trans
    (and_congr Iff.rfl ((hc x.val).trans (hu_formula_read p x)))⟩

/-- Full Separation on an individual HU set follows if its members
are also uniform between grades two and three. -/
theorem hu_full_separation_on_uniform3_members (T : Theory m)
    (X : HUObject m) (hU : ∀ x, m 2 x X.val → U m 3 x)
    (p : Formula (HUObject m)) :
    ∃ Y : HUObject m, ∀ x : HUObject m,
      m 2 x.val Y.val ↔ m 2 x.val X.val ∧ p.sat (internalHUMembership m) x := by
  let q : Formula (HUObject m) := .conj (.mem 1 (.var 0) (.par X)) p
  have read (x : HUObject m) :
      q.sat (internalHUMembership m) x ↔
        m 2 x.val X.val ∧ p.sat (internalHUMembership m) x := Iff.rfl
  have members (x : A) (h : ∃ hx : HU m x, q.sat (internalHUMembership m) ⟨x, hx⟩) :
      m 2 x X.val := by
    obtain ⟨hx, hq⟩ := h
    exact ((read ⟨x, hx⟩).mp hq).1
  obtain ⟨Y, hY, exactY⟩ := hu_definable_collection_of_uniform3 T
    (hu_formula_definable3 q) (fun _ ⟨hx, _⟩ => hx) (fun x h => hU x (members x h))
  exact ⟨⟨Y, hY⟩, fun x => ((exactY x.val).trans (hu_formula_read q x)).trans (read x)⟩

/-- Even without an HU codomain bound, every internal definable range has
a grade-three representation. Functionality is unnecessary at this grade. -/
theorem hu_range_rep3 (T : Theory m) (X : HUObject m) (p : Formula (HUObject m)) :
    ∃ c, Rep m 3 c (fun y => ∃ hy : HU m y,
      ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x ⟨y, hy⟩) := by
  let q : Formula (HUObject m) := .ex 0 (.conj (.mem 1 (.var 0) (.par X)) p)
  have read (y : HUObject m) :
      q.sat (internalHUMembership m) y ↔
        ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x y := by
    simp [q, Formula.sat, Formula.eval, Term.eval, put, internalHUMembership, HUPairSat]
  obtain ⟨c, hc⟩ := comprehend T (by decide) (hu_formula_definable3 q)
  exact ⟨c, fun y => (hc y).trans (exists_congr (fun hy => read ⟨y, hy⟩))⟩

/-- For the grade-three ranges provided by the ambient theory, the exact model
obligation for full Replacement is preservation of those extensions at grade two. -/
theorem hu_replacement_iff_lower_definable_ranges (T : Theory m) :
    HUFullReplacement m ↔
      ∀ (X : HUObject m) (p : Formula (HUObject m)), p.belowLevel 2 →
        (∀ x : HUObject m, m 2 x.val X.val → ∃! y, HUPairSat m p x y) →
        ∀ c, Rep m 3 c (fun y => ∃ hy : HU m y,
          ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x ⟨y, hy⟩) →
        ∃ Y, Rep m 2 Y (fun y => m 3 y c) := by
  constructor
  · intro replacement X p allowed functional c hc
    obtain ⟨Y, hY⟩ := replacement X p allowed functional
    refine ⟨Y.val, fun y => ?_⟩
    constructor
    · intro hy
      have hHU := hu_member2 Y.property hy
      exact (hc y).mpr ⟨hHU, (hY ⟨y, hHU⟩).mp hy⟩
    · intro hy
      obtain ⟨hHU, hr⟩ := (hc y).mp hy
      exact (hY ⟨y, hHU⟩).mpr hr
  · intro lower X p allowed functional
    obtain ⟨c, hc⟩ := hu_range_rep3 T X p
    obtain ⟨Y, hY⟩ := lower X p allowed functional c hc
    have L := T.levels 2 le_rfl
    have hHU : HU m Y := hu_collection L.comp L.uc (fun y hy =>
      ((hc y).mp ((hY y).mp hy)).choose)
    refine ⟨⟨Y, hHU⟩, fun y => (hY y.val).trans ((hc y.val).trans ?_)⟩
    rcases y with ⟨y, hy⟩
    exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨hy, hr⟩⟩


open MLEST.CompositionArithmetic
variable {B : Type} (F : ShiftFrame A B)

/-- The subset of the lower stage corresponding to an upper predicate. -/
def shiftedExtension (P : A → Prop) : Set B := { y | P (F.j.symm y) }

theorem shift_hu_rep_iff (T : TwoLevelTheory F.membership) {P : A → Prop}
    (hHU : ∀ x, P x → HU F.membership x) :
    (∃ a, HU F.membership a ∧ Rep F.membership 2 a P) ↔
      shiftedExtension F P ∈ Set.range F.b := by
  constructor
  · rintro ⟨a, _, ha⟩
    refine ⟨a, Set.ext (fun y => ?_)⟩
    obtain ⟨x, rfl⟩ := F.j.surjective y
    simpa [shiftedExtension] using ((F.mem2 x a).symm.trans (ha x))
  · rintro ⟨a, ha⟩
    have hr : Rep F.membership 2 a P := by
      intro x
      rw [F.mem2, ha]
      change P (F.j.symm (F.j x)) ↔ P x
      rw [F.j.symm_apply_apply]
    exact ⟨a, hu_collection T.at2.comp T.at2.uc (fun x hx => hHU x ((hr x).mp hx)), hr⟩

/-- Only internally definable traces and functional ranges must enter the
lower reservoir. Ordinary HU closure then supplies the hereditary witnesses. -/
theorem shift_schemes_of_reservoir_closure (T : TwoLevelTheory F.membership)
    (traces : ∀ (X : HUObject F.membership) (p : Formula (HUObject F.membership)),
      p.belowLevel 2 → shiftedExtension F
        (fun x => F.membership 2 x X.val ∧
          ∃ hx : HU F.membership x, p.sat (internalHUMembership F.membership) ⟨x, hx⟩)
        ∈ Set.range F.b)
    (ranges : ∀ (X : HUObject F.membership) (p : Formula (HUObject F.membership)),
      p.belowLevel 2 →
      (∀ x : HUObject F.membership, F.membership 2 x.val X.val →
        ∃! y, HUPairSat F.membership p x y) →
      shiftedExtension F (fun y => ∃ hy : HU F.membership y,
        ∃ x : HUObject F.membership, F.membership 2 x.val X.val ∧
          HUPairSat F.membership p x ⟨y, hy⟩) ∈ Set.range F.b) :
    HUFullSeparation F.membership ∧ HUFullReplacement F.membership := by
  constructor
  · intro X p hp
    obtain ⟨a, ha, exactA⟩ :=
      (shift_hu_rep_iff F T (fun _ h => hu_member2 X.property h.1)).mpr (traces X p hp)
    exact ⟨⟨a, ha⟩, fun x => (exactA x.val).trans (and_congr Iff.rfl (hu_formula_read p x))⟩
  · intro X p hp functional
    obtain ⟨a, ha, exactA⟩ :=
      (shift_hu_rep_iff F T (fun _ ⟨hy, _⟩ => hy)).mpr (ranges X p hp functional)
    refine ⟨⟨a, ha⟩, fun y => (exactA y.val).trans ?_⟩
    rcases y with ⟨y, hy⟩
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩

/-- In a countable shift, an externally infinite extension cannot have
all its external subsets represented in the reservoir. -/
theorem shift_countable_not_all_subsets [Countable A] {X : A}
    (e : Nat ↪ (F.b X)) : ∃ s : Set B, s ⊆ F.b X ∧ s ∉ Set.range F.b := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
  let s : Set B := {y | ∃ a : A, (e (f a)).val = y ∧ y ∉ F.b a}
  refine ⟨s, ?_, ?_⟩
  · rintro y ⟨a, rfl, _⟩
    exact (e (f a)).property
  · rintro ⟨a, ha⟩
    let y := (e (f a)).val
    have hd : y ∈ s ↔ y ∉ F.b a := by
      constructor
      · rintro ⟨c, he, hn⟩
        have eq : c = a := hf (e.injective (Subtype.ext he))
        exact eq ▸ hn
      · intro hn
        exact ⟨a, rfl, hn⟩
    rw [ha] at hd
    tauto


/-- Rename free variables by f and give each bound variable a fresh index. -/
private def renameTerm (f : Nat → Nat) : Term A → Term A
  | .var i => .var (f i)
  | .par a => .par a

private def renameFormula (f : Nat → Nat) (fresh : Nat) : Formula A → Formula A
  | .eq a b => .eq (renameTerm f a) (renameTerm f b)
  | .mem i a b => .mem i (renameTerm f a) (renameTerm f b)
  | .neg p => .neg (renameFormula f fresh p)
  | .conj p q => .conj (renameFormula f fresh p) (renameFormula f fresh q)
  | .disj p q => .disj (renameFormula f fresh p) (renameFormula f fresh q)
  | .impl p q => .impl (renameFormula f fresh p) (renameFormula f fresh q)
  | .iff p q => .iff (renameFormula f fresh p) (renameFormula f fresh q)
  | .all i p => .all fresh (renameFormula (put f i fresh) (fresh + 1) p)
  | .ex i p => .ex fresh (renameFormula (put f i fresh) (fresh + 1) p)

private theorem renameFormula_below (p : Formula A) (f : Nat → Nat)
    (fresh n : Nat) : (renameFormula f fresh p).belowLevel n ↔ p.belowLevel n := by
  induction p generalizing f fresh <;> simp_all [renameFormula, Formula.belowLevel]

private theorem eval_renameTerm (a : Term A) (f : Nat → Nat) (e v : Nat → A)
    (he : ∀ i, v (f i) = e i) : (renameTerm f a).eval v = a.eval e := by
  cases a with
  | var i => exact he i
  | par a => rfl

private theorem fresh_put (f : Nat → Nat) (fresh i : Nat) (e v : Nat → A)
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

private theorem eval_renameFormula (p : Formula A) (f : Nat → Nat)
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

/-- A functional instance whose values already have an HU bound. -/
def HUReplacementWithBound (m : Membership A) : Prop :=
  ∀ (X B : HUObject m) (p : Formula (HUObject m)), p.belowLevel 2 →
    (∀ x : HUObject m, m 2 x.val X.val → ∃! y, HUPairSat m p x y) →
    (∀ x y : HUObject m, m 2 x.val X.val → HUPairSat m p x y → m 2 y.val B.val) →
    ∃ Y : HUObject m, ∀ y : HUObject m,
      m 2 y.val Y.val ↔ ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x y

private theorem exists_hu_nonmember (T : AtLevel m 2) (X : HUObject m) :
    ∃ r : HUObject m, ¬ m 2 r.val X.val := by
  obtain ⟨r, hr⟩ := T.comp
    (.conj (.mem 1 (.var 0) (.par X.val)) (.neg (.mem 1 (.var 0) (.var 0))))
    (by simp [Formula.belowLevel])
  have hr' (x : A) : m 2 x r ↔ m 1 x X.val ∧ ¬ m 1 x x := hr x
  have hR : HU m r := hu_collection T.comp T.uc
    (fun x hx => hu_member1 X.property ((hr' x).mp hx).1)
  refine ⟨⟨r, hR⟩, fun hx => ?_⟩
  have hx' := (hu_uniform X.property r).mpr hx
  have hrr := (hu_uniform hR r).trans (hr' r)
  tauto

private theorem hu_adjoin (T : AtLevel m 2) (X r : HUObject m) :
    ∃ B : HUObject m, ∀ y : HUObject m, m 2 y.val B.val ↔ m 2 y.val X.val ∨ y = r := by
  obtain ⟨b, hb⟩ := T.comp
    (.disj (.mem 1 (.var 0) (.par X.val)) (.eq (.var 0) (.par r.val)))
    (by simp [Formula.belowLevel])
  have hb' (x : A) : m 2 x b ↔ m 1 x X.val ∨ x = r.val := hb x
  have hB : HU m b := by
    apply hu_collection T.comp T.uc
    intro x hx
    rcases (hb' x).mp hx with hx | rfl
    · exact hu_member1 X.property hx
    · exact r.property
  exact ⟨⟨b, hB⟩, fun y => (hb' y.val).trans
    (or_congr (hu_uniform X.property y.val) Subtype.ext_iff.symm)⟩

/-- Separation follows already from exact Replacement with an existing HU
bound. The false branch maps to a tag outside the original HU set. -/
theorem hu_full_separation_of_bounded_replacement (T : AtLevel m 2)
    (replace : HUReplacementWithBound m) : HUFullSeparation m := by
  classical
  intro X p hp
  obtain ⟨r, hr⟩ := exists_hu_nonmember T X
  obtain ⟨B, hB⟩ := hu_adjoin T X r
  let test := renameFormula (fun _ => 0) 2 p
  let q : Formula (HUObject m) :=
    .disj (.conj test (.eq (.var 1) (.var 0)))
      (.conj (.neg test) (.eq (.var 1) (.par r)))
  have hq : q.belowLevel 2 := by
    simp [q, test, Formula.belowLevel, renameFormula_below, hp]
  have read (x y : HUObject m) :
      HUPairSat m q x y ↔
        (p.sat (internalHUMembership m) x ∧ y = x) ∨
        (¬ p.sat (internalHUMembership m) x ∧ y = r) := by
    have ht : test.eval (internalHUMembership m) (put (fun _ => y) 0 x) ↔
        p.sat (internalHUMembership m) x :=
      eval_renameFormula p (fun _ => 0) 2 (fun _ => x) _ (fun _ => by omega) (by simp [put])
    simp [HUPairSat, q, Formula.eval, Term.eval, put, ht]
  have functional (x : HUObject m) (_ : m 2 x.val X.val) : ∃! y, HUPairSat m q x y := by
    by_cases hx : p.sat (internalHUMembership m) x
    · refine ⟨x, (read x x).mpr (Or.inl ⟨hx, rfl⟩), fun y hy => ?_⟩
      simpa [hx] using (read x y).mp hy
    · refine ⟨r, (read x r).mpr (Or.inr ⟨hx, rfl⟩), fun y hy => ?_⟩
      simpa [hx] using (read x y).mp hy
  have bound (x y : HUObject m) (hx : m 2 x.val X.val) (hy : HUPairSat m q x y) :
      m 2 y.val B.val := by
    rcases (read x y).mp hy with ⟨_, he⟩ | ⟨_, he⟩
    · exact (hB y).mpr (Or.inl (he.symm ▸ hx))
    · exact (hB y).mpr (Or.inr he)
  obtain ⟨R, hR⟩ := replace X B q hq functional bound
  obtain ⟨Y, hY⟩ := T.comp
    (.conj (.mem 1 (.var 0) (.par X.val)) (.mem 1 (.var 0) (.par R.val)))
    (by simp [Formula.belowLevel])
  have hY' (x : A) : m 2 x Y ↔ m 1 x X.val ∧ m 1 x R.val := hY x
  have hHU : HU m Y := hu_collection T.comp T.uc
    (fun x hx => hu_member1 X.property ((hY' x).mp hx).1)
  refine ⟨⟨Y, hHU⟩, fun y => ((hY' y.val).trans
    (and_congr (hu_uniform X.property y.val) (hu_uniform R.property y.val))).trans ?_⟩
  constructor
  · rintro ⟨hy, hRy⟩
    obtain ⟨x, _, hxy⟩ := (hR y).mp hRy
    rcases (read x y).mp hxy with ⟨hp', rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hy, hp'⟩
    · exact False.elim (hr hy)
  · rintro ⟨hy, hp'⟩
    exact ⟨hy, (hR y).mpr ⟨y, hy, (read y y).mpr (Or.inl ⟨hp', rfl⟩)⟩⟩

theorem hu_bounded_replacement_iff_separation (T : AtLevel m 2) :
    HUReplacementWithBound m ↔ HUFullSeparation m := by
  refine ⟨hu_full_separation_of_bounded_replacement T, ?_⟩
  intro sep X B p hp _ bound
  let q : Formula (HUObject m) := .ex 0 (.conj (.mem 1 (.var 0) (.par X)) p)
  have hq : q.belowLevel 2 := by simp [q, Formula.belowLevel, hp]
  obtain ⟨Y, hY⟩ := sep B q hq
  have read (y : HUObject m) :
      q.sat (internalHUMembership m) y ↔
        ∃ x : HUObject m, m 2 x.val X.val ∧ HUPairSat m p x y := by
    simp [q, Formula.sat, Formula.eval, Term.eval, put, internalHUMembership, HUPairSat]
  refine ⟨Y, fun y => ?_⟩
  constructor
  · intro hy
    exact (read y).mp ((hY y).mp hy).2
  · rintro ⟨x, hx, hp'⟩
    exact (hY y).mpr ⟨bound x y hx hp', (read y).mpr ⟨x, hx, hp'⟩⟩

theorem hu_full_replacement_implies_separation (T : AtLevel m 2)
    (replace : HUFullReplacement m) : HUFullSeparation m :=
  (hu_bounded_replacement_iff_separation T).mp
    (fun X _ p hp functional _ => replace X p hp functional)

/-- Only functional ranges need to enter the shifted reservoir. Exact
Separation follows using the already checked bounded-instance reduction. -/
theorem shift_both_schemes_of_functional_ranges (T : TwoLevelTheory F.membership)
    (ranges : ∀ (X : HUObject F.membership) (p : Formula (HUObject F.membership)),
      p.belowLevel 2 →
      (∀ x : HUObject F.membership, F.membership 2 x.val X.val →
        ∃! y, HUPairSat F.membership p x y) →
      shiftedExtension F (fun y => ∃ hy : HU F.membership y,
        ∃ x : HUObject F.membership, F.membership 2 x.val X.val ∧
          HUPairSat F.membership p x ⟨y, hy⟩) ∈ Set.range F.b) :
    HUFullSeparation F.membership ∧ HUFullReplacement F.membership := by
  have replacement : HUFullReplacement F.membership := by
    intro X p allowed functional
    obtain ⟨a, ha, exactA⟩ :=
      (shift_hu_rep_iff F T (fun _ ⟨hy, _⟩ => hy)).mpr (ranges X p allowed functional)
    refine ⟨⟨a, ha⟩, fun y => (exactA y.val).trans ?_⟩
    rcases y with ⟨y, hy⟩
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hy, h⟩⟩
  exact ⟨hu_full_replacement_implies_separation T.at2 replacement, replacement⟩

end MLEST.HUInfinity

#print axioms MLEST.HUInfinity.hu_bounded_replacement_iff_separation
#print axioms MLEST.HUInfinity.hu_full_replacement_implies_separation

#print axioms MLEST.HUInfinity.shift_both_schemes_of_functional_ranges
