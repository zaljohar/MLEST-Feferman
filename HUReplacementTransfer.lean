import HUReplacementSyntax
import HUBoundedReplacement
import HUMeasurableGroundFibers
import HUMeasurableDiagram

noncomputable section
namespace MLEST.HUInfinity
open MLEST.Reference MLEST.CompositionArithmetic MLEST.Feferman
open ReplacementSyntax MeasurableCylinder MeasurableHull
open FirstOrder FirstOrder.Language Filter
open scoped Cardinal Filter

variable {A B : Type} {m : Membership A} {m' : Membership B}

theorem openValid_equiv (e : A ≃ B)
    (mem : ∀ i x y, m' i (e x) (e y) ↔ m i x y)
    (q : Formula Empty) (low : q.belowLevel 2) :
    OpenValid m' q ↔ OpenValid m q := by
  have eval (v : Nat → A) :
      (mapFormula (Empty.elim : Empty → B) q).eval m' (e ∘ v) ↔
        (mapFormula (Empty.elim : Empty → A) q).eval m v := by
    have h := map_eval_equiv e (fun i _ _ => mem i)
      (mapFormula (Empty.elim : Empty → A) q) v ((map_below _ _ _).mpr low)
    rwa [map_comp, show e ∘ (Empty.elim : Empty → A) = (Empty.elim : Empty → B)
      from funext (fun x => x.elim)] at h
  constructor
  · intro h v
    exact (eval v).mp (h _)
  · intro h v
    have he : e ∘ (e.symm ∘ v) = v := funext (fun i => e.apply_symm_apply (v i))
    exact he ▸ (eval (e.symm ∘ v)).mpr (h _)

def markedReplacementLaw (p : Formula Nat) : Formula Unit :=
  guardedClosure (ER.markedHUFormula ()) 7 (openReplacement p)

def markedDomain (r : Membership A) (j : A ≃ A) (upper x : A) : Prop :=
  (ER.markedHUFormula upper 0).sat (shiftMarked r j) x

theorem markedHU_map (upper : A) (i : Nat) :
    mapFormula (fun _ : Unit => upper) (ER.markedHUFormula () i) =
      ER.markedHUFormula upper i := by rfl

theorem marked_domain_eval (r : Membership A) (j : A ≃ A) (upper : A) (i : Nat) (e : Nat → A) :
    (mapFormula (fun _ : Unit => upper) (ER.markedHUFormula () i)).eval
      (shiftMarked r j) e ↔ markedDomain r j upper (e i) := by
  rw [markedHU_map, markedDomain, Formula.sat, ER.markedHUFormula_eval, ER.markedHUFormula_eval]

theorem markedReplacementLaw_iff [Nonempty A] (r : Membership A) (j : A ≃ A) (upper : A)
    [Nonempty (Subtype (markedDomain r j upper))] (p : Formula Nat) :
    (∀ x, (mapFormula (fun _ : Unit => upper) (markedReplacementLaw p)).sat (shiftMarked r j) x) ↔
      OpenValid (restrictedMembership (shiftMarked r j) 7 (markedDomain r j upper))
        (openReplacement p) :=
  guardedClosure_iff _ _ 7 (marked_domain_eval r j upper) _

namespace ER.CountableDiagram

variable [Nonempty A] {names : Nat → A}

def stageHUEquivMarked (D : ER.CountableDiagram m names) (Laws : ER.ReadoutLaws m) :
    HUObject (D.frame Laws).membership ≃ Subtype (markedDomain D.r D.j (D.c 0)) where
  toFun x := ⟨x.val.val,
    (D.frame_hu_iff_marked_formula Laws (fun _ => x.val.val) 0 x.val.property).mp x.property⟩
  invFun x := by
    have stage : D.r 5 (D.c 0) x.val :=
      ((ER.markedHUFormula_eval D.r D.j (D.c 0) (fun _ => x.val) 0).mp x.property).1
    exact ⟨⟨x.val, stage⟩,
      (D.frame_hu_iff_marked_formula Laws (fun _ => x.val) 0 stage).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hu_replacement_of_marked_laws (D : ER.CountableDiagram m names) (Laws : ER.ReadoutLaws m)
    (hN : HasHUNNO (D.frame Laws).membership)
    (valid : ∀ p : Formula Nat, p.belowLevel 2 → ∀ x,
      (mapFormula (fun _ : Unit => D.c 0) (markedReplacementLaw p)).sat (shiftMarked D.r D.j) x) :
    HUFullReplacement (D.frame Laws).membership := by
  letI : Nonempty D.B := D.inhabited
  letI : Nonempty (HUObject (D.frame Laws).membership) := by
    obtain ⟨n, z, s, hn, _⟩ := hN
    exact ⟨⟨n, hn⟩⟩
  let e := D.stageHUEquivMarked Laws
  letI : Nonempty (Subtype (markedDomain D.r D.j (D.c 0))) := ⟨e (Classical.choice inferInstance)⟩
  have mem (i : Nat) (x y : HUObject (D.frame Laws).membership) :
      restrictedMembership (shiftMarked D.r D.j) 7 (markedDomain D.r D.j (D.c 0)) i (e x) (e y) ↔
        internalHUMembership (D.frame Laws).membership i x y := by
    change D.r 7 x.val.val y.val.val ↔ (D.frame Laws).membership 2 x.val y.val
    exact ((D.stageHU_mem Laws x y i)).symm
  have allOpen (p : Formula Nat) (hp : p.belowLevel 2) :
      OpenValid (internalHUMembership (D.frame Laws).membership) (openReplacement p) :=
    (openValid_equiv e mem _ (openReplacement_low p hp)).mp
      ((markedReplacementLaw_iff D.r D.j (D.c 0) p).mp (valid p hp))
  intro X p hp
  exact (all_openReplacement_iff.mp allOpen p hp) X

end ER.CountableDiagram

namespace LargeArrayData
variable {I : Type} [LinearOrder I] [CylinderInput I] [Nonempty A]
variable {κ δ : Cardinal.{0}} (G : LargeArrayData I m κ δ)

local instance : L.Structure G.Node := structureOf G.auxiliaryMembership

/-- External range closure implies validity of each marked first-order
Replacement instance in the full measurable diagram. -/
theorem full_stage_marked_replacement_laws
    (closure : ∀ X : G.FullAux, G.fullStageHU X →
      ∀ f : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X} → G.FullAux,
        (∀ x, G.fullStageHU (f x)) →
        ∃ Y, G.fullStageHU Y ∧ ∀ y, G.auxMem 7 y Y ↔ ∃ x, f x = y)
    (inhabited : ∃ x, G.fullStageHU x) (p : Formula Nat) :
    ∀ z, (mapFormula (fun _ : Unit => G.upperPoint) (markedReplacementLaw p)).sat
      (shiftMarked G.auxMem (shiftEquiv (-1))) z := by
  classical
  let D := markedDomain G.auxMem (shiftEquiv (-1)) G.upperPoint
  change ∃ x, D x at inhabited
  letI : Nonempty (Subtype D) := ⟨⟨Classical.choose inhabited, Classical.choose_spec inhabited⟩⟩
  apply (markedReplacementLaw_iff G.auxMem (shiftEquiv (-1)) G.upperPoint p).mpr
  apply (openReplacement_iff p).mpr
  intro t X functional
  have down (x : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X.val}) : D x.val :=
    G.fullStageHU_member X.property x.property.1 x.property.2
  let lift (x : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X.val}) : Subtype D := ⟨x.val, down x⟩
  have total (x : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X.val}) :=
    (functional (lift x) x.property.2).exists
  let f (x : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X.val}) := Classical.choose (total x)
  obtain ⟨Y, hY, read⟩ := closure X.val X.property (fun x => (f x).val) (fun x => (f x).property)
  refine ⟨⟨Y, hY⟩, fun y => ?_⟩
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (read y.val).mp hy
    have e : f x = y := Subtype.ext hx
    exact ⟨lift x, x.property.2, e ▸ Classical.choose_spec (total x)⟩
  · rintro ⟨x, hmem, hpair⟩
    have upper : G.InUpper x.val := ((G.fullStageHU_read x.val).mp x.property).1
    let z : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X.val} := ⟨x.val, upper, hmem⟩
    have h := (functional x hmem).unique
      (Classical.choose_spec (total z)) hpair
    exact (read y.val).mpr ⟨z, congrArg Subtype.val h⟩

end LargeArrayData
end MLEST.HUInfinity
