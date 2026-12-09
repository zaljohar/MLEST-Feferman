import MLEST.CountableAuxiliaryShift
import MLEST.AuxiliarySchema

namespace MLEST.Reference.CountableShiftReduction
open FirstOrder FirstOrder.Language

variable {B : Type} {m : Membership B} {j : B ≃ B} {seed : Set B}

/-- Relation zero in the reduced marked language is exactly the graph
of the restricted shift. The original positive relations are retained. -/
theorem marked_membership (C : CountableShiftReduction m j seed) :
    letI : L.Structure B := structureOf (shiftMarked m j)
    membershipOf ↥C.H = shiftMarked C.reduct C.shift := by
  funext n x y
  change shiftMarked m j n x.val y.val = shiftMarked C.reduct C.shift n x y
  by_cases hn : n = 0
  · subst n
    simp only [shiftMarked, if_pos rfl]
    exact propext ⟨fun h => Subtype.ext ((C.commute x).trans h),
      fun h => (C.commute x).symm.trans (congrArg Subtype.val h)⟩
  · simp [shiftMarked, hn, reduct]

theorem marked_sat_iff (C : CountableShiftReduction m j seed)
    (p : MLEST.Formula ↥C.H) (x : ↥C.H) :
    (mapFormula Subtype.val p).sat (shiftMarked m j) x.val ↔
      p.sat (shiftMarked C.reduct C.shift) x := by
  letI : L.Structure B := structureOf (shiftMarked m j)
  let e : L.ElementaryEmbedding ↥C.H B := C.H.subtype
  have h := elem_sat e p x
  rw [membership_structure, C.marked_membership] at h
  exact h

theorem marked_all_iff (C : CountableShiftReduction m j seed)
    (p : MLEST.Formula ↥C.H) :
    (∀ x : B, (mapFormula Subtype.val p).sat (shiftMarked m j) x) ↔
      ∀ x : ↥C.H, p.sat (shiftMarked C.reduct C.shift) x := by
  letI : L.Structure B := structureOf (shiftMarked m j)
  letI : Nonempty ↥C.H := C.nonempty
  let e : L.ElementaryEmbedding ↥C.H B := C.H.subtype
  have h := elem_all_sat e p
  rw [membership_structure, C.marked_membership] at h
  exact h

/-- Transfer for complete schemas in the marked language, including
formulas that use relation zero. -/
theorem marked_schema_iff (C : CountableShiftReduction m j seed)
    [Nonempty B] {P : Type} [Countable P] (p : MLEST.Formula P) :
    SchemaValid (shiftMarked m j) p ↔ SchemaValid (shiftMarked C.reduct C.shift) p := by
  letI : Nonempty ↥C.H := C.nonempty
  have openIff (q : MLEST.Formula Empty) :
      OpenValid (shiftMarked m j) q ↔ OpenValid (shiftMarked C.reduct C.shift) q := by
    apply (auxValid_closeAll _ q).symm.trans
    apply Iff.trans _ (auxValid_closeAll _ q)
    let Q : MLEST.Formula ↥C.H := mapFormula Empty.elim (closeAll q)
    have h := C.marked_all_iff Q
    have he : (Subtype.val ∘ (Empty.elim : Empty → ↥C.H)) = (Empty.elim : Empty → B) :=
      funext (fun x => x.elim)
    simpa only [Q, map_comp, he, AuxValid] using h
  obtain ⟨tag, hinj⟩ := Countable.exists_injective_nat P
  exact (schemaValid_abstract _ p tag hinj).trans
    ((openIff (abstractFormula tag p)).trans (schemaValid_abstract _ p tag hinj).symm)

end MLEST.Reference.CountableShiftReduction

#print axioms MLEST.Reference.CountableShiftReduction.marked_schema_iff
