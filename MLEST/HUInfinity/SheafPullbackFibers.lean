import MLEST.HUInfinity.SheafPointwise
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A} {S : HUSite m}

def PullbackFibers {P X Y Z : HUPresheaf S}
    (p : P ⟶ X) (q : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) : Prop :=
  ∀ c (x : Fiber X c) (y : Fiber Y c), homApp f c x = homApp g c y →
    ∃! z : Fiber P c, homApp p c z = x ∧ homApp q c z = y

def PullbackLiftRel {P X Y W : HUPresheaf S}
    (p : P ⟶ X) (q : P ⟶ Y) (a : W ⟶ X) (b : W ⟶ Y) : NRel A :=
  fun c w z => ∃ x y, Ter m 2 a.val c w x ∧ Ter m 2 b.val c w y ∧
    Ter m 2 p.val c z x ∧ Ter m 2 q.val c z y

theorem pullbackLiftRel_law {P X Y Z W : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : PullbackFibers p q f g) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : a ≫ f = b ≫ g) :
    NatLaw m S.cat (W.code.read m) (P.code.read m) (PullbackLiftRel p q a b) := by
  constructor
  · rintro c w z ⟨x, y, ha, _hb, hp, _hq⟩
    exact ⟨(a.property.law.typed c w x ha).1, (p.property.law.typed c z x hp).1⟩
  · intro c w hw
    let ww : Fiber W c := ⟨w, hw⟩
    let x := homApp a c ww
    let y := homApp b c ww
    have he : homApp f c x = homApp g c y := by
      simpa only [homApp_comp] using congrArg (fun k => homApp k c ww) hab
    obtain ⟨z, hz, unique⟩ := hP c x y he
    refine ⟨z.val, ⟨x.val, y.val, homApp_spec a c ww, homApp_spec b c ww,
      (homApp_eq_iff p c z x).mp hz.1, (homApp_eq_iff q c z y).mp hz.2⟩, ?_⟩
    rintro z' ⟨x', y', ha, hb, hp, hq⟩
    have ex : x' = x.val := nat_unique a.property.law ha (homApp_spec a c ww)
    have ey : y' = y.val := nat_unique b.property.law hb (homApp_spec b c ww)
    subst x'
    subst y'
    let zz : Fiber P c := ⟨z', (p.property.law.typed c z' x.val hp).1⟩
    exact congrArg Subtype.val (unique zz
      ⟨(homApp_eq_iff p c zz x).mpr hp, (homApp_eq_iff q c zz y).mpr hq⟩)
  · rintro c d u w w' z z' hu hww' ⟨x, y, ha, hb, hp, hq⟩ hzz'
    obtain ⟨x', hxx', _⟩ := X.valid.law.total c d u x hu
      (a.property.law.typed d w x ha).2
    obtain ⟨y', hyy', _⟩ := Y.valid.law.total c d u y hu
      (b.property.law.typed d w y hb).2
    exact ⟨x', y', a.property.law.natural c d u w w' x x' hu hww' ha hxx',
      b.property.law.natural c d u w w' y y' hu hww' hb hyy',
      p.property.law.natural c d u z z' x x' hu hzz' hp hxx',
      q.property.law.natural c d u z z' y y' hu hzz' hq hyy'⟩

noncomputable def huPullbackLift {P X Y Z W : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : PullbackFibers p q f g) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : a ≫ f = b ≫ g) : W ⟶ P :=
  huHomOfRelation (PullbackLiftRel p q a b) (pullbackLiftRel_law hP a b hab)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huPullbackLift_read {P X Y Z W : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : PullbackFibers p q f g) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : a ≫ f = b ≫ g) (c w z : A) :
    Ter m 2 (huPullbackLift hP a b hab).val c w z ↔ PullbackLiftRel p q a b c w z :=
  huHomOfRelation_read _ _ _ c w z

theorem huPullbackLift_fst {P X Y Z W : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : PullbackFibers p q f g) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : a ≫ f = b ≫ g) : huPullbackLift hP a b hab ≫ p = a := by
  apply hu_hom_ext
  intro c w x
  rw [hu_comp_read]
  constructor
  · rintro ⟨z, hz, hp⟩
    obtain ⟨x', y, ha, _hb, hp', _hq⟩ := (huPullbackLift_read hP a b hab c w z).mp hz
    exact nat_unique p.property.law hp' hp ▸ ha
  · intro ha
    obtain ⟨z, hz, _⟩ := (huPullbackLift hP a b hab).property.law.total c w
      (a.property.law.typed c w x ha).1
    obtain ⟨x', y, ha', _hb, hp, _hq⟩ := (huPullbackLift_read hP a b hab c w z).mp hz
    exact ⟨z, hz, nat_unique a.property.law ha' ha ▸ hp⟩

theorem huPullbackLift_snd {P X Y Z W : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : PullbackFibers p q f g) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : a ≫ f = b ≫ g) : huPullbackLift hP a b hab ≫ q = b := by
  apply hu_hom_ext
  intro c w y
  rw [hu_comp_read]
  constructor
  · rintro ⟨z, hz, hq⟩
    obtain ⟨x, y', _ha, hb, _hp, hq'⟩ := (huPullbackLift_read hP a b hab c w z).mp hz
    exact nat_unique q.property.law hq' hq ▸ hb
  · intro hb
    obtain ⟨z, hz, _⟩ := (huPullbackLift hP a b hab).property.law.total c w
      (b.property.law.typed c w y hb).1
    obtain ⟨x, y', _ha, hb', _hp, hq⟩ := (huPullbackLift_read hP a b hab c w z).mp hz
    exact ⟨z, hz, nat_unique b.property.law hb' hb ▸ hq⟩

theorem huPullbackLift_unique {P X Y Z W : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hP : PullbackFibers p q f g) (a : W ⟶ X) (b : W ⟶ Y)
    (hab : a ≫ f = b ≫ g) (t : W ⟶ P) (ht₁ : t ≫ p = a) (ht₂ : t ≫ q = b) :
    t = huPullbackLift hP a b hab := by
  apply hom_ext_app
  intro c w
  have he : homApp f c (homApp a c w) = homApp g c (homApp b c w) := by
    simpa only [homApp_comp] using congrArg (fun k => homApp k c w) hab
  obtain ⟨z, _hz, unique⟩ := hP c (homApp a c w) (homApp b c w) he
  apply (unique (homApp t c w) ?_).trans (unique (homApp (huPullbackLift hP a b hab) c w) ?_).symm
  · constructor
    · simpa only [homApp_comp] using congrArg (fun k => homApp k c w) ht₁
    · simpa only [homApp_comp] using congrArg (fun k => homApp k c w) ht₂
  · constructor
    · simpa only [homApp_comp] using congrArg (fun k => homApp k c w) (huPullbackLift_fst hP a b hab)
    · simpa only [homApp_comp] using congrArg (fun k => homApp k c w) (huPullbackLift_snd hP a b hab)

noncomputable def huPullback_isLimit_of_fibers {P X Y Z : HUPresheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (he : p ≫ f = q ≫ g) (hP : PullbackFibers p q f g) :
    IsLimit (PullbackCone.mk p q he) :=
  PullbackCone.IsLimit.mk he
    (fun s => huPullbackLift hP s.fst s.snd s.condition)
    (fun s => huPullbackLift_fst hP s.fst s.snd s.condition)
    (fun s => huPullbackLift_snd hP s.fst s.snd s.condition)
    (fun s t h₁ h₂ => huPullbackLift_unique hP s.fst s.snd s.condition t h₁ h₂)

theorem sheaf_isPullback_of_fibers {P X Y Z : HUSheaf S}
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (he : p ≫ f = q ≫ g) (hP : PullbackFibers p.hom q.hom f.hom g.hom) :
    IsPullback p q f g := by
  apply IsPullback.of_isLimit (c := PullbackCone.mk p q he)
  apply PullbackCone.IsLimit.mk he
    (fun s => ObjectProperty.homMk (huPullbackLift hP s.fst.hom s.snd.hom
      (congrArg (fun k => k.hom) s.condition)))
  · intro s
    apply ObjectProperty.hom_ext
    exact huPullbackLift_fst hP s.fst.hom s.snd.hom (congrArg (fun k => k.hom) s.condition)
  · intro s
    apply ObjectProperty.hom_ext
    exact huPullbackLift_snd hP s.fst.hom s.snd.hom (congrArg (fun k => k.hom) s.condition)
  · intro s t h₁ h₂
    apply ObjectProperty.hom_ext
    exact huPullbackLift_unique hP s.fst.hom s.snd.hom
      (congrArg (fun k => k.hom) s.condition) t.hom
      (congrArg (fun k => k.hom) h₁) (congrArg (fun k => k.hom) h₂)

end MLEST.HUInfinity.Sheafification
