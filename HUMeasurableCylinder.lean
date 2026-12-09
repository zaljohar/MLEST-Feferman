import MLEST.HUInfinity.MeasurableShift
import Mathlib.Data.Finset.Sort
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! Ordered finite-coordinate ultrafilter.  This is a direct substitute for
Ramsey/compactness/Skolemization: the Fubini decisions on finite cylinders
extend to an ultrafilter on all assignments. Only the restriction to
finite-support predicates is shift invariant; no claim is made about an
invariant ultrafilter on the full power set. -/
noncomputable section
namespace MLEST.HUInfinity.MeasurableCylinder
open Filter
open scoped Filter

variable {I : Type} (U : Ultrafilter I)

abbrev Assign (I : Type) := Int → I

def Depends (s : Finset Int) (P : (Assign I) → Prop) : Prop :=
  ∀ v w, (∀ i ∈ s, v i = w i) → (P v ↔ P w)

open MLEST.HUInfinity.Measurable (iter)

theorem iter_mono (l : List Int) {P Q : (Assign I) → Prop} (h : ∀ v, P v → Q v) (v : (Assign I)) :
    iter U l P v → iter U l Q v := by
  induction l generalizing v with
  | nil => exact h v
  | cons i l ih => exact fun H => H.mono (fun n hn => ih _ hn)

theorem iter_congr (l : List Int) {P Q : (Assign I) → Prop} (h : ∀ v, P v ↔ Q v) (v : (Assign I)) :
    iter U l P v ↔ iter U l Q v :=
  ⟨iter_mono U l (fun v => (h v).mp) v, iter_mono U l (fun v => (h v).mpr) v⟩

theorem iter_and (l : List Int) (P Q : (Assign I) → Prop) (v : (Assign I)) :
    iter U l (fun v => P v ∧ Q v) v ↔ iter U l P v ∧ iter U l Q v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    change (∀ᶠ n in (↑U : Filter I), iter U l (fun v => P v ∧ Q v) (Function.update v i n)) ↔ _
    simp only [ih, iter, Filter.eventually_and]

theorem iter_not (l : List Int) (P : (Assign I) → Prop) (v : (Assign I)) :
    iter U l (fun v => ¬ P v) v ↔ ¬ iter U l P v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    change (∀ᶠ n in (↑U : Filter I), iter U l (fun v => ¬ P v) (Function.update v i n)) ↔ _
    simp only [ih, iter, Ultrafilter.eventually_not]

theorem iter_const (l : List Int) (p : Prop) (v : (Assign I)) :
    iter U l (fun _ => p) v ↔ p := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih => simp only [iter, ih, Filter.eventually_const]

/-- Updating the same coordinates to the same values erases all initial
assignment differences on those coordinates. -/
theorem iter_agree {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P)
    (l : List Int) (v w : (Assign I))
    (hw : ∀ i ∈ s, i ∉ l → v i = w i) : iter U l P v ↔ iter U l P w := by
  induction l generalizing v w with
  | nil => exact h v w (fun i hi => hw i hi (by simp))
  | cons i l ih =>
    change (∀ᶠ n in (↑U : Filter I), iter U l P (Function.update v i n)) ↔
      (∀ᶠ n in (↑U : Filter I), iter U l P (Function.update w i n))
    have hh (n : I) : iter U l P (Function.update v i n) ↔ iter U l P (Function.update w i n) := by
      apply ih
      intro j hj hjl
      by_cases he : j = i
      · subst j; simp
      · simp only [Function.update_of_ne he]
        exact hw j hj (by simp [he,hjl])
    exact ⟨fun H => H.mono (fun n hn => (hh n).mp hn),
      fun H => H.mono (fun n hn => (hh n).mpr hn)⟩

/-- Fubini integration ignores coordinates outside the finite support. -/
theorem iter_filter {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P)
    (l : List Int) (v : (Assign I)) :
    iter U l P v ↔ iter U (l.filter (fun i => decide (i ∈ s))) P v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ s
    · rw [List.filter_cons]
      simp only [decide_eq_true hi, ite_true, iter]
      exact ⟨fun H => H.mono (fun n hn => (ih _).mp hn),
        fun H => H.mono (fun n hn => (ih _).mpr hn)⟩
    · rw [List.filter_cons]
      simp only [decide_eq_false hi, iter]
      have he (n : I) : iter U l P (Function.update v i n) ↔ iter U l P v := by
        apply iter_agree U h
        intro j hj _
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        simp [Function.update_of_ne hne]
      constructor
      · intro H
        obtain ⟨n,hn⟩ := H.exists
        exact (ih v).mp ((he n).mp hn)
      · intro H
        exact Filter.Eventually.of_forall (fun n => (he n).mpr ((ih v).mpr H))

def ordered (s : Finset Int) : List Int := s.sort (· ≤ ·)

theorem ordered_filter {s t : Finset Int} (h : s ⊆ t) :
    (ordered t).filter (fun i => decide (i ∈ s)) = ordered s := by
  classical
  let l := (ordered t).filter (fun i => decide (i ∈ s))
  have hc : l.toFinset = s := by
    ext i
    simp only [l,List.mem_toFinset,List.mem_filter,ordered,Finset.mem_sort,decide_eq_true_eq]
    exact ⟨fun hi => hi.2, fun hi => ⟨h hi,hi⟩⟩
  have hn : l.Nodup := (Finset.sort_nodup t (· ≤ ·)).filter _
  have hp : l.Pairwise (· ≤ ·) := (Finset.pairwise_sort t (· ≤ ·)).filter _
  have he := (List.toFinset_sort (· ≤ ·) hn).mpr hp
  rw [hc] at he
  exact he.symm

def Good (s : Finset Int) (P : (Assign I) → Prop) : Prop :=
  Depends s P ∧ ∀ v, iter U (ordered s) P v

theorem good_enlarge {s t : Finset Int} {P : (Assign I) → Prop} (h : s ⊆ t) (H : Good U s P) : Good U t P := by
  refine ⟨fun v w hv => H.1 v w (fun i hi => hv i (h hi)),fun v => ?_⟩
  apply (iter_filter U H.1 (ordered t) v).mpr
  rw [ordered_filter h]
  exact H.2 v

theorem good_decides {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P) :
    Good U s P ∨ Good U s (fun v => ¬ P v) := by
  classical
  let v₀ : (Assign I) := fun _ => Classical.choice (Filter.nonempty_of_neBot (↑U : Filter I))
  have he (v : (Assign I)) : iter U (ordered s) P v ↔ iter U (ordered s) P v₀ :=
    iter_agree U h _ _ _ (fun i hi hn => False.elim (hn ((Finset.mem_sort (· ≤ ·)).mpr hi)))
  by_cases H : iter U (ordered s) P v₀
  · exact Or.inl ⟨h,fun v => (he v).mpr H⟩
  · exact Or.inr ⟨fun v w hw => not_congr (h v w hw),fun v =>
      (iter_not U _ _ _).mpr (fun hv => H ((he v).mp hv))⟩

def cylinders : Set (Set (Assign I)) := {q | ∃ s, Good U s (fun v => v ∈ q)}

theorem cyl_univ : Set.univ ∈ cylinders U := by
  refine ⟨∅,fun _ _ _ => Iff.rfl,fun v => ?_⟩
  simp [ordered,iter]

theorem cyl_inter {q r : Set (Assign I)} (hq : q ∈ cylinders U) (hr : r ∈ cylinders U) : q ∩ r ∈ cylinders U := by
  obtain ⟨s,hs⟩ := hq
  obtain ⟨t,ht⟩ := hr
  have hs' := good_enlarge U (t := s ∪ t) Finset.subset_union_left hs
  have ht' := good_enlarge U (t := s ∪ t) Finset.subset_union_right ht
  refine ⟨s ∪ t, fun v w h => and_congr (hs'.1 v w h) (ht'.1 v w h),fun v => ?_⟩
  exact (iter_and U _ _ _ _).mpr ⟨hs'.2 v,ht'.2 v⟩

theorem iter_exists (l : List Int) (P : (Assign I) → Prop) (v : (Assign I)) (h : iter U l P v) : ∃ w, P w := by
  induction l generalizing v with
  | nil => exact ⟨v,h⟩
  | cons i l ih =>
    obtain ⟨n,hn⟩ := h.exists
    exact ih _ hn

theorem cyl_nonempty {q : Set (Assign I)} (hq : q ∈ cylinders U) : q.Nonempty := by
  obtain ⟨s,hs⟩ := hq
  exact iter_exists U _ _ _ (hs.2 (fun _ => Classical.choice (Filter.nonempty_of_neBot (↑U : Filter I))))

theorem cylinders_fip (T : Finset (Set (Assign I))) (h : ↑T ⊆ cylinders U) : (⋂₀ (↑T : Set (Set (Assign I)))).Nonempty := by
  classical
  apply cyl_nonempty U
  induction T using Finset.induction_on with
  | empty => simpa using cyl_univ U
  | insert q T hn ih =>
    rw [Finset.coe_insert,Set.sInter_insert]
    exact cyl_inter U (h (by simp)) (ih (fun r hr => h (by simp [hr])))

/-- One single ultrafilter simultaneously realizes every finite ordered
cylinder decision; this is not a separate hypothesis. -/
theorem exists_ordered_ultrafilter : ∃ F : Ultrafilter (Assign I), cylinders U ⊆ (↑F : Filter (Assign I)).sets :=
  Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty (cylinders U) (cylinders_fip U)

noncomputable def orderedUF : Ultrafilter (Assign I) := Classical.choose (exists_ordered_ultrafilter U)

theorem orderedUF_contains : cylinders U ⊆ (↑(orderedUF U) : Filter (Assign I)).sets :=
  Classical.choose_spec (exists_ordered_ultrafilter U)

theorem eventually_good {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P) :
    (∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), P v) ↔ Good U s P := by
  constructor
  · intro H
    rcases good_decides U h with hg | hg
    · exact hg
    · have hn : ∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), ¬ P v := orderedUF_contains U ⟨s,hg⟩
      obtain ⟨v,hv,hnv⟩ := (H.and hn).exists
      exact False.elim (hnv hv)
  · intro H
    exact orderedUF_contains U ⟨s,H⟩

def move (k : Int) (v : (Assign I)) : (Assign I) := fun i => v (i+k)
def moveEmb (k : Int) : Int ↪ Int := ⟨fun i => i+k,by intro a b h; change a + k = b + k at h; omega⟩

theorem move_update (k i : Int) (v : (Assign I)) (n : I) :
    move k (Function.update v (i+k) n) = Function.update (move k v) i n := by
  funext j
  by_cases hj : j = i
  · subst j; simp [move]
  · have hne : j+k ≠ i+k := by omega
    simp [move,Function.update_of_ne hj,Function.update_of_ne hne]

theorem iter_move (l : List Int) (P : (Assign I) → Prop) (k : Int) (v : (Assign I)) :
    iter U (l.map (fun i => i+k)) (fun v => P (move k v)) v ↔ iter U l P (move k v) := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons,iter,ih,move_update]

theorem ordered_move (s : Finset Int) (k : Int) :
    ordered (s.map (moveEmb k)) = (ordered s).map (fun i => i+k) := by
  symm
  apply Finset.map_sort (moveEmb k) s (· ≤ ·) (· ≤ ·)
  intro a _ b _
  change a ≤ b ↔ a+k ≤ b+k
  omega

theorem depends_move {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P) (k : Int) :
    Depends (s.map (moveEmb k)) (fun v => P (move k v)) := by
  intro v w hv
  apply h
  intro i hi
  exact hv (i+k) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)

theorem good_move {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P) (k : Int) :
    Good U s P ↔ Good U (s.map (moveEmb k)) (fun v => P (move k v)) := by
  constructor
  · intro H
    refine ⟨depends_move h k,fun v => ?_⟩
    rw [ordered_move]
    exact (iter_move U _ _ _ _).mpr (H.2 _)
  · intro H
    refine ⟨h,fun v => ?_⟩
    have he := H.2 (move (-k) v)
    rw [ordered_move] at he
    have hh := (iter_move U _ _ _ _).mp he
    have hv : move k (move (-k) v) = v := by funext i; simp only [move]; congr 1; omega
    simpa only [hv] using hh

/-- The key replacement for the compactness/indiscernibility assertion. -/
theorem eventually_move {s : Finset Int} {P : (Assign I) → Prop} (h : Depends s P) (k : Int) :
    (∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), P v) ↔
    ∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), P (move k v) :=
  (eventually_good U h).trans ((good_move U h k).trans (eventually_good U (depends_move h k)).symm)

/-- Strict tails in the base ultrafilter induce ordered coordinates. -/
theorem coordinate_order [LinearOrder I]
    (tails : ∀ x : I, ∀ᶠ y in (↑U : Filter I), x < y) (i j : Int) (h : i < j) :
    ∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), v i < v j := by
  let s : Finset Int := {i,j}
  have hd : Depends s (fun v : Assign I => v i < v j) := by
    intro v w hw
    change v i < v j ↔ w i < w j
    rw [hw i (by simp [s]),hw j (by simp [s])]
  apply (eventually_good U hd).mpr
  refine ⟨hd,fun v => ?_⟩
  have hs : ordered s = [i,j] := by
    unfold ordered s
    rw [Finset.sort_insert (· ≤ ·) (by simp [h.le]) (by simp [h.ne]),Finset.sort_singleton]
  rw [hs]
  change ∀ᶠ n in (↑U : Filter I), ∀ᶠ m in (↑U : Filter I),
    Function.update (Function.update v i n) j m i < Function.update (Function.update v i n) j m j
  exact Filter.Eventually.of_forall (fun n =>
    (tails n).mono (fun m hm => by simpa [Function.update_of_ne h.ne] using hm))


private theorem ordered_union_of_lt {s t : Finset Int}
    (h : ∀ i ∈ s, ∀ j ∈ t, i < j) :
    ordered (s ∪ t) = ordered s ++ ordered t := by
  classical
  have cross : ∀ i ∈ ordered s, ∀ j ∈ ordered t, i < j :=
    fun i hi j hj => h i ((Finset.mem_sort _).mp hi) j ((Finset.mem_sort _).mp hj)
  have nodup : (ordered s ++ ordered t).Nodup := by
    refine List.Nodup.append (Finset.sort_nodup _ _) (Finset.sort_nodup _ _) ?_
    intro i hi hj
    exact (lt_irrefl i) (cross i hi i hj)
  have sorted : (ordered s ++ ordered t).Pairwise (· ≤ ·) := by
    rw [List.pairwise_append]
    exact ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
      fun i hi j hj => (cross i hi j hj).le⟩
  have cards : (ordered s ++ ordered t).toFinset = s ∪ t := by
    ext i
    simp [ordered]
  have eq := (List.toFinset_sort (· ≤ ·) nodup).mpr sorted
  simpa [ordered, cards] using eq

private theorem iter_append_blocks (l r : List Int) (P : Assign I → Prop) (v : Assign I) :
    iter U (l ++ r) P v ↔ iter U l (iter U r P) v := by
  induction l generalizing v with
  | nil => rfl
  | cons i l ih =>
      change (∀ᶠ t in (↑U : Filter I), iter U (l ++ r) P (Function.update v i t)) ↔
        ∀ᶠ t in (↑U : Filter I), iter U l (iter U r P) (Function.update v i t)
      exact ⟨fun h => h.mono (fun t ht => (ih _).mp ht),
        fun h => h.mono (fun t ht => (ih _).mpr ht)⟩

/-- A finitely supported function invariant modulo the cylinder filter under
all integer translations has an almost-everywhere constant value. -/
theorem fixed_cylinder_is_constant {X : Type} {f : Assign I → X} {s : Finset Int}
    (support : ∀ v w, (∀ i ∈ s, v i = w i) → f v = f w)
    (fixed : ∀ k : Int, ∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), f v = f (move k v)) :
    ∃ a, ∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), f v = a := by
  classical
  let k : Int := 2 * (s.sup Int.natAbs : Nat) + 1
  let t := s.map (moveEmb k)
  have separated (i : Int) (hi : i ∈ s) (j : Int) (hj : j ∈ t) : i < j := by
    obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_map.mp hj
    have hi' := Finset.le_sup (f := Int.natAbs) hi
    have hj' := Finset.le_sup (f := Int.natAbs) hj₀
    change i < j₀ + k
    dsimp [k]
    omega
  have hs (a : X) : Depends s (fun v => f v = a) :=
    fun v w h => by
      change f v = a ↔ f w = a
      rw [support v w h]
  have ht (a : X) : Depends t (fun v => f (move k v) = a) := depends_move (hs a) k
  have agree : Depends (s ∪ t) (fun v => f v = f (move k v)) := by
    intro v w h
    have h₁ := support v w (fun i hi => h i (Finset.mem_union_left _ hi))
    have h₂ := support (move k v) (move k w) (fun i hi =>
      h (i+k) (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, hi, rfl⟩)))
    change f v = f (move k v) ↔ f w = f (move k w)
    rw [h₁, h₂]
  have whole := ((eventually_good U agree).mp (fixed k)).2
  let v : Assign I := fun _ => Classical.choice (Filter.nonempty_of_neBot (↑U : Filter I))
  have hBlocks := whole v
  rw [ordered_union_of_lt separated] at hBlocks
  obtain ⟨w, hw⟩ := iter_exists U (ordered s) _ v
    ((iter_append_blocks U _ _ _ _).mp hBlocks)
  have hleft : iter U (ordered t) (fun z => f z = f w) w := by
    have he : (ordered t).filter (fun i => decide (i ∈ s)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i hi
      have ht' : i ∈ t := (Finset.mem_sort _).mp hi
      simpa using (fun hi' : i ∈ s => (lt_irrefl i) (separated i hi' i ht'))
    apply (iter_filter U (hs (f w)) _ _).mpr
    rw [he]
    rfl
  have hr := (iter_and U _ _ _ _).mpr ⟨hw, hleft⟩
  have hconst : iter U (ordered t) (fun z => f (move k z) = f w) w :=
    iter_mono U _ (fun _ h => h.1.symm.trans h.2) w hr
  have all : Good U t (fun z => f (move k z) = f w) := by
    refine ⟨ht _, fun z => ?_⟩
    apply (iter_agree U (ht (f w)) _ z w
      (fun i hi hn => False.elim (hn ((Finset.mem_sort _).mpr hi)))).mpr hconst
  exact ⟨f w, (eventually_good U (hs (f w))).mpr ((good_move U (hs (f w)) k).mpr all)⟩

open scoped Cardinal

/-- Completeness is required only for families of cardinality below δ. -/
def CompleteBelow (δ : Cardinal.{0}) : Prop :=
  ∀ (J : Type) (_ : #J < δ) (P : J → I → Prop),
    (∀ j, ∀ᶠ i in (↑U : Filter I), P j i) →
    ∀ᶠ i in (↑U : Filter I), ∀ j, P j i

theorem small_value_constant {δ : Cardinal.{0}} (complete : CompleteBelow U δ)
    {X : Type} (small : #X < δ) (f : I → X) :
    ∃ a, ∀ᶠ i in (↑U : Filter I), f i = a := by
  classical
  by_contra h
  have avoids (x : X) : ∀ᶠ i in (↑U : Filter I), f i ≠ x :=
    Ultrafilter.eventually_not.mpr (fun hx => h ⟨x, hx⟩)
  obtain ⟨i, hi⟩ := (complete X small (fun x i => f i ≠ x) avoids).exists
  exact hi (f i) rfl

theorem small_iter_value_constant {δ : Cardinal.{0}} (complete : CompleteBelow U δ)
    {X : Type} (small : #X < δ) (f : Assign I → X) (l : List Int) (v : Assign I) :
    ∃ a, iter U l (fun w => f w = a) v := by
  classical
  induction l generalizing v with
  | nil => exact ⟨f v, rfl⟩
  | cons i l ih =>
      let g (t : I) : X := Classical.choose (ih (Function.update v i t))
      have spec (t : I) := Classical.choose_spec (ih (Function.update v i t))
      obtain ⟨a, ha⟩ := small_value_constant U complete small g
      exact ⟨a, ha.mono fun t ht => ht ▸ spec t⟩

/-- A nonprincipal complete ultrafilter on an initial ordinal contains every
strict tail, using only that the proper initial segments are small. -/
theorem complete_nonprincipal_tails [LinearOrder I] {δ : Cardinal.{0}}
    (complete : CompleteBelow U δ)
    (nonprincipal : ∀ x : I, ∀ᶠ y in (↑U : Filter I), y ≠ x)
    (small : ∀ x : I, #(Set.Iic x) < δ) (x : I) :
    ∀ᶠ y in (↑U : Filter I), x < y := by
  have h := complete (Set.Iic x) (small x) (fun j y => y ≠ j.val)
    (fun j => nonprincipal j.val)
  exact h.mono (fun y hy => lt_of_not_ge (fun hyx => hy ⟨y, hyx⟩ rfl))

theorem measurable_ordinal_tails {δ : Cardinal.{0}}
    (U : Ultrafilter δ.ord.ToType) (infinite : Cardinal.aleph0 ≤ δ)
    (complete : CompleteBelow U δ)
    (nonprincipal : ∀ x : δ.ord.ToType, ∀ᶠ y in (↑U : Filter δ.ord.ToType), y ≠ x)
    (x : δ.ord.ToType) : ∀ᶠ y in (↑U : Filter δ.ord.ToType), x < y := by
  apply complete_nonprincipal_tails U complete nonprincipal _ x
  intro y
  have card : #δ.ord.ToType = δ := by rw [Cardinal.mk_ord_toType]
  simpa only [card] using Cardinal.mk_Iic_lt y (by rw [card, Ordinal.type_toType]) (by simpa [card] using infinite)

/-- Each single coordinate has exactly the original ultrafilter marginal. -/
theorem coordinate_eventually (i : Int) (P : I → Prop) :
    (∀ᶠ v in (↑(orderedUF U) : Filter (Assign I)), P (v i)) ↔
      ∀ᶠ x in (↑U : Filter I), P x := by
  have supported : Depends ({i} : Finset Int) (fun v => P (v i)) := by
    intro v w h
    exact Iff.of_eq (congrArg P (h i (by simp)))
  rw [eventually_good U supported]
  have read (v : Assign I) :
      iter U (ordered {i}) (fun w => P (w i)) v ↔ ∀ᶠ x in (↑U : Filter I), P x := by
    simp [ordered, iter]
  constructor
  · intro h
    let v : Assign I := fun _ => Classical.choice (Filter.nonempty_of_neBot (↑U : Filter I))
    exact (read v).mp (h.2 v)
  · intro h
    exact ⟨supported, fun v => (read v).mpr h⟩

end MLEST.HUInfinity.MeasurableCylinder

#print axioms MLEST.HUInfinity.MeasurableCylinder.exists_ordered_ultrafilter
#print axioms MLEST.HUInfinity.MeasurableCylinder.fixed_cylinder_is_constant

#print axioms MLEST.HUInfinity.MeasurableCylinder.measurable_ordinal_tails
