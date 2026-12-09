import HUMeasurableHull
import HUMarkedReduction
import MLEST.HUInfinity.ERCountable

noncomputable section
namespace MLEST.HUInfinity.MeasurableHull
open FirstOrder FirstOrder.Language
open MLEST.Reference MLEST.HUInfinity.ER
open MLEST.HUInfinity.MeasurableCylinder (CompleteBelow)
open scoped Cardinal Filter

variable {δ : Cardinal.{0}} {A : Type} [Nonempty A]

/-- Connect the measurable shift to the repository's countable-stage
readout while retaining elementarity in the language with the shift. -/
theorem measurable_countable_diagram
    (uncountable : Cardinal.aleph0 < δ) (U : Ultrafilter δ.ord.ToType)
    (complete : CompleteBelow U δ)
    (nonprincipal : ∀ a : δ.ord.ToType, ∀ᶠ b in (↑U : Filter δ.ord.ToType), b ≠ a)
    (m : Membership A) (q : δ.ord.ToType → A) (hq : Function.Injective q)
    (hs : ∀ i, m 1 (q i) (q i))
    (ho : ∀ i k, i < k → m 4 (q i) (q k))
    (names : Nat → A) :
    letI : L.Structure A := structureOf m
    letI : CylinderInput δ.ord.ToType :=
      ⟨U, MeasurableCylinder.measurable_ordinal_tails U uncountable.le complete nonprincipal⟩
    let B := Hull (I := δ.ord.ToType) A
    let j : B ≃ B := shiftEquiv (-1)
    ∃ D : CountableDiagram m names, ∃ e : D.B → B,
      Function.Injective e ∧ (∀ x, e (D.j x) = j (e x)) ∧
      (∀ i, e (D.c i) = point q i) ∧
      (∀ i, e (D.named i) = groundEmbedding (names i)) ∧
      (∀ (p : MLEST.Formula D.B) x,
        (mapFormula e p).sat (shiftMarked (membershipOf B) j) (e x) ↔
          p.sat (shiftMarked D.r D.j) x) ∧
      ∀ p : MLEST.Formula D.B,
        (∀ x, (mapFormula e p).sat (shiftMarked (membershipOf B) j) x) ↔
          ∀ x, p.sat (shiftMarked D.r D.j) x := by
  classical
  dsimp only
  let I := δ.ord.ToType
  letI : L.Structure A := structureOf m
  letI : CylinderInput I :=
    ⟨U, MeasurableCylinder.measurable_ordinal_tails U uncountable.le complete nonprincipal⟩
  let B := Hull (I := I) A
  let r := membershipOf B
  let shift : B ≃ B := shiftEquiv (-1)
  let cFull : Int → B := point q
  have injectiveC : Function.Injective cFull := point_injective hq
  have step (i : Int) : shift (cFull i) = cFull (i - 1) := by
    simpa [shift, cFull, shiftEquiv, sub_eq_add_neg] using translate_point q i (-1)
  letI : Infinite B := Infinite.of_injective cFull injectiveC
  let seed : Set B := Set.range cFull ∪ Set.range ((groundEmbedding (I := I)) ∘ names)
  have hseed : seed.Countable := (Set.countable_range _).union (Set.countable_range _)
  have hne : seed.Nonempty := ⟨cFull 0,Or.inl ⟨0,rfl⟩⟩
  obtain ⟨C⟩ := exists_countable_shift_reduction r shift seed hseed hne
  let c : Int → ↥C.H := fun i => ⟨cFull i,C.contains (Or.inl ⟨i,rfl⟩)⟩
  let t : Nat → ↥C.H := fun i => ⟨(groundEmbedding (I := I)) (names i),C.contains (Or.inr ⟨i,rfl⟩)⟩
  have hrel (n : Nat) (x y : B) : r n x y ↔ r n (shift x) (shift y) := by
    simpa [r,shift,shiftEquiv,mem_realize,Function.comp_apply] using
      translate_formula (atomMem n (0 : Fin 2) 1) ![x,y] (-1)
  have hsort : ∀ i, r 1 (cFull i) (cFull i) := by
    intro i
    have hh := point_unary (atomMem 1 (0 : Fin 1) 0) q (by
      intro k
      simpa [mem_realize,membership_structure] using hs k) i
    simpa [r,mem_realize] using hh
  have horder : ∀ i k, i < k → r 4 (cFull i) (cFull k) := by
    intro i k hik
    have hh := point_ordered_pair (atomMem 4 (0 : Fin 2) 1) q (by
      intro a b hab
      simpa [mem_realize,membership_structure] using ho a b hab) hik
    simpa [r,mem_realize] using hh
  let D : CountableDiagram m names := by
    refine ⟨↥C.H,C.nonempty,C.countable.to_subtype,C.reduct,C.shift,c,t,
      ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro i k h
      exact injectiveC (congrArg Subtype.val h)
    · intro i
      apply Subtype.ext
      exact (C.commute _).trans (step i)
    · intro i
      apply Subtype.ext
      exact (C.commute _).trans (translate_ground (-1) (names i))
    · intro n x y hn
      exact C.shift_preserves (fun n x y _ => hrel n x y) n hn x y
    · intro i
      exact hsort i
    · intro i k h
      exact horder i k h
    · intro p n hp
      have h₁ := elem_all_sat (groundEmbedding (I := I)) (mapFormula names p)
      rw [map_comp,membership_structure] at h₁
      have h₂ := C.all_iff (mapFormula t p) n ((map_below _ _ _).mpr hp)
      rw [map_comp] at h₂
      have he : (Subtype.val ∘ t) = ((groundEmbedding (I := I)) ∘ names) := rfl
      rw [he] at h₂
      exact h₁.symm.trans h₂
    · intro ℓ i hsmall x hx
      let p := atomMem ℓ (1 : Fin 2) 0
      let a : Fin 1 → A := fun _ => names i
      have hground (y : A) : p.Realize (Fin.snoc a y) ↔ m ℓ y (names i) := by
        have h0 : (Fin.snoc a y : Fin 2 → A) 0 = names i := by simp [a,Fin.snoc]
        have h1 : (Fin.snoc a y : Fin 2 → A) 1 = y := by simp [Fin.snoc]
        simp only [p,mem_realize,membership_structure,h0,h1]
      have hset : ({y : A | p.Realize (Fin.snoc a y)} : Set A) =
          {y : A | m ℓ y (names i)} := Set.ext hground
      have htarget : p.Realize (Fin.snoc ((groundEmbedding (I := I)) ∘ a) x.val) := by
        have h0 : (Fin.snoc ((groundEmbedding (I := I)) ∘ a) x.val : Fin 2 → B) 0 = (groundEmbedding (I := I)) (names i) := by
          simp [a,Fin.snoc,Function.comp_apply]
        have h1 : (Fin.snoc ((groundEmbedding (I := I)) ∘ a) x.val : Fin 2 → B) 1 = x.val := by
          simp [Fin.snoc]
        simp only [p,mem_realize,h0,h1]
        exact hx
      have hsmall' : ({y : A | p.Realize (Fin.snoc a y)} : Set A).Countable := by
        rw [hset]
        exact hsmall
      apply Subtype.ext
      have hcard := (Cardinal.mk_le_aleph0_iff.mpr hsmall').trans_lt uncountable
      obtain ⟨y, _, hy⟩ := small_ground_fiber_exact complete p a hcard x.val htarget
      exact (C.commute x).trans (hy ▸ translate_ground (-1) y)

  exact ⟨D, Subtype.val, Subtype.val_injective, C.commute, fun _ => rfl,
    fun _ => rfl, C.marked_sat_iff, C.marked_all_iff⟩

end MLEST.HUInfinity.MeasurableHull

#print axioms MLEST.HUInfinity.MeasurableHull.measurable_countable_diagram
