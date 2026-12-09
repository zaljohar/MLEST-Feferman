import MLEST.HUInfinity.Hereditary
import MLEST.MRPPT.Presheaves

/-!
# HU closure of grade-two presheaf codes

These proofs use only the existing predicates and HU closure lemmas; they
introduce no axiom or additional collection hypothesis. Compilation and
integration status are recorded in `HU_SHEAFIFICATION_STATUS.md`.

The conclusion is closure of the actual fiber, action and transformation
codes. This file does not assert a bundled equivalence of presheaf categories
or a sheafification theorem.
-/

namespace MLEST.HUInfinity

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- Pointwise HU fiber witnesses. Their uniform choice is not assumed. -/
def HUFibers (m : Membership A) (C : CatFields A) (F : PData A) : Prop :=
  ∀ c, Ob m C c → ∃ b, HU m b ∧ ∀ x, F.fib c x ↔ m 2 x b

/-- Every member of an HU-valued fiber is HU. -/
theorem hu_fiber_member {C : CatFields A} {F : PData A}
    (HF : PshLaw m C F) (hF : HUFibers m C F)
    {c x : A} (hx : F.fib c x) : HU m x := by
  obtain ⟨b, hb, he⟩ := hF c (HF.typedFib c x hx)
  exact hu_member2 hb ((he x).mp hx)

/-- An exact grade-two binary code with HU coordinates is itself HU. -/
theorem hu_exact_bin (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {g : A} {R : A → A → Prop}
    (hg : ExactBin m 2 g R)
    (hR : ∀ x y, R x y → HU m x ∧ HU m y) : HU m g := by
  apply hu_collection comp uc
  intro p hp
  obtain ⟨x, y, hxy, hr⟩ := (hg p).mp hp
  exact hu_pair comp uc ext (hR x y hr).1 (hR x y hr).2 hxy

/-- An exact grade-two ternary code with HU coordinates is itself HU. -/
theorem hu_exact_ter (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {g : A} {R : A → A → A → Prop}
    (hg : ExactTer m 2 g R)
    (hR : ∀ x y z, R x y z → HU m x ∧ HU m y ∧ HU m z) :
    HU m g := by
  apply hu_collection comp uc
  intro p hp
  obtain ⟨x, y, z, hxyz, hr⟩ := (hg p).mp hp
  exact hu_triple comp uc ext (hR x y z hr).1
    (hR x y z hr).2.1 (hR x y z hr).2.2 hxyz

/-- The exact fiber code is the HU tagged total space of the presheaf. -/
theorem hu_presheaf_fiber_code (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {C : CatFields A} {F : PData A} {p : A}
    (hC : HU m C.objects) (HF : PshLaw m C F)
    (hF : HUFibers m C F) (hp : ExactBin m 2 p F.fib) : HU m p := by
  apply hu_exact_bin comp uc ext hp
  intro c x hx
  exact ⟨hu_member2 hC (HF.typedFib c x hx), hu_fiber_member HF hF hx⟩

/-- The exact restriction-action code is HU as well. -/
theorem hu_presheaf_action_code (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {C : CatFields A} {F : PData A} {q : A}
    (LC : CatLaws m C) (hC : HU m C.arrows) (HF : PshLaw m C F)
    (hF : HUFibers m C F) (hq : ExactTer m 2 q F.act) : HU m q := by
  apply hu_exact_ter comp uc ext hq
  intro u x y hu
  obtain ⟨c, d, hhom, hx, hy⟩ := HF.typedAct u x y hu
  have ha : m 2 u C.arrows := (graph_endpoints LC.1 hhom.1).1
  exact ⟨hu_member2 hC ha, hu_fiber_member HF hF hx,
    hu_fiber_member HF hF hy⟩

/-- The existing `PRep m 2 F` witnesses can be retained with HU proofs.
No new total-space existence or uniform fiber-choice premise is introduced. -/
theorem hu_presheaf_codes (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {C : CatFields A} {F : PData A}
    (LC : CatLaws m C) (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    (HF : PshLaw m C F) (hF : HUFibers m C F) (hrep : PRep m 2 F) :
    ∃ p q, HU m p ∧ HU m q ∧
      ExactBin m 2 p F.fib ∧ ExactTer m 2 q F.act := by
  obtain ⟨p, q, hp, hq⟩ := hrep
  exact ⟨p, q, hu_presheaf_fiber_code comp uc ext hC0 HF hF hp,
    hu_presheaf_action_code comp uc ext LC hC1 HF hF hq, hp, hq⟩

/-- Exact grade-two natural-transformation codes between these presheaves
are HU. The proof uses their typing, not a new comprehension assertion. -/
theorem hu_natural_transformation_code (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {C : CatFields A} {F G : PData A}
    {t : NRel A} {n : A} (hC0 : HU m C.objects)
    (HF : PshLaw m C F) (HG : PshLaw m C G)
    (hF : HUFibers m C F) (hG : HUFibers m C G)
    (Ht : NatLaw m C F G t) (hn : ExactTer m 2 n t) : HU m n := by
  apply hu_exact_ter comp uc ext hn
  intro c x y ht
  obtain ⟨hx, hy⟩ := Ht.typed c x y ht
  exact ⟨hu_member2 hC0 (HF.typedFib c x hx),
    hu_fiber_member HF hF hx, hu_fiber_member HG hG hy⟩

/-- Retain the original represented transformation together with its HU proof. -/
theorem hu_natural_transformation_exists (comp : CompAt m 2) (uc : UCAt m 2)
    (ext : Ext m 1) {C : CatFields A} {F G : PData A} {t : NRel A}
    (hC0 : HU m C.objects) (HF : PshLaw m C F) (HG : PshLaw m C G)
    (hF : HUFibers m C F) (hG : HUFibers m C G)
    (Ht : NatLaw m C F G t) (hrep : NRep m 2 t) :
    ∃ n, HU m n ∧ ExactTer m 2 n t := by
  obtain ⟨n, hn⟩ := hrep
  exact ⟨n, hu_natural_transformation_code comp uc ext hC0 HF HG hF hG Ht hn, hn⟩

end MLEST.HUInfinity
