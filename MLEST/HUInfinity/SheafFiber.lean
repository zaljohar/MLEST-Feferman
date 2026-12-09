import MLEST.HUInfinity.SheafCategories

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory

variable {A : Type} {m : Membership A} {S : HUSite m}

/-- The external readout of one represented fiber. -/
abbrev Fiber (F : HUPresheaf S) (c : A) := { x : A // (F.code.read m).fib c x }

noncomputable def homApp {F G : HUPresheaf S} (f : F ⟶ G) (c : A)
    (x : Fiber F c) : Fiber G c :=
  let h := (f.property.law.total c x.val x.property).exists
  ⟨Classical.choose h, (f.property.law.typed c x.val _ (Classical.choose_spec h)).2⟩

theorem homApp_spec {F G : HUPresheaf S} (f : F ⟶ G) (c : A)
    (x : Fiber F c) : Ter m 2 f.val c x.val (homApp f c x).val :=
  Classical.choose_spec (f.property.law.total c x.val x.property).exists

theorem homApp_eq_iff {F G : HUPresheaf S} (f : F ⟶ G) (c : A)
    (x : Fiber F c) (y : Fiber G c) : homApp f c x = y ↔ Ter m 2 f.val c x.val y.val := by
  constructor
  · rintro rfl
    exact homApp_spec f c x
  · intro h
    apply Subtype.ext
    exact nat_unique f.property.law (homApp_spec f c x) h

@[simp] theorem homApp_id (F : HUPresheaf S) (c : A) (x : Fiber F c) :
    homApp (𝟙 F) c x = x :=
  (homApp_eq_iff _ _ _ _).mpr ((hu_id_read F c x.val x.val).mpr ⟨x.property, rfl⟩)

@[simp] theorem homApp_comp {F G H : HUPresheaf S} (f : F ⟶ G) (g : G ⟶ H)
    (c : A) (x : Fiber F c) : homApp (f ≫ g) c x = homApp g c (homApp f c x) :=
  (homApp_eq_iff _ _ _ _).mpr ((hu_comp_read f g c _ _).mpr
    ⟨_, homApp_spec f c x, homApp_spec g c (homApp f c x)⟩)

theorem hom_ext_app {F G : HUPresheaf S} {f g : F ⟶ G}
    (h : ∀ c (x : Fiber F c), homApp f c x = homApp g c x) : f = g := by
  apply hu_hom_ext
  intro c x y
  constructor
  · intro hxy
    let xx : Fiber F c := ⟨x, (f.property.law.typed c x y hxy).1⟩
    let yy : Fiber G c := ⟨y, (f.property.law.typed c x y hxy).2⟩
    exact (homApp_eq_iff g c xx yy).mp ((h c xx).symm.trans
      ((homApp_eq_iff f c xx yy).mpr hxy))
  · intro hxy
    let xx : Fiber F c := ⟨x, (g.property.law.typed c x y hxy).1⟩
    let yy : Fiber G c := ⟨y, (g.property.law.typed c x y hxy).2⟩
    exact (homApp_eq_iff f c xx yy).mp ((h c xx).trans
      ((homApp_eq_iff g c xx yy).mpr hxy))

/-- Represent an explicitly definable natural relation by its actual HU graph. -/
noncomputable def huHomOfRelation {F G : HUPresheaf S} (t : NRel A)
    (ht : NatLaw m S.cat (F.code.read m) (G.code.read m) t)
    (hr : NRep m 2 t) : F ⟶ G :=
  ⟨Classical.choose (natural_code_of_grade_two S.theory S.objects_hu F.valid G.valid ht hr),
    (Classical.choose_spec
      (natural_code_of_grade_two S.theory S.objects_hu F.valid G.valid ht hr)).1⟩

theorem huHomOfRelation_read {F G : HUPresheaf S} (t : NRel A)
    (ht : NatLaw m S.cat (F.code.read m) (G.code.read m) t)
    (hr : NRep m 2 t) (c x y : A) :
    Ter m 2 (huHomOfRelation t ht hr).val c x y ↔ t c x y :=
  (Classical.choose_spec
    (natural_code_of_grade_two S.theory S.objects_hu F.valid G.valid ht hr)).2 c x y

/-- An exact represented presheaf with HU values has HU total codes.
The representation hypothesis is essential: arbitrary external predicates
are not comprehended here. -/
theorem hu_presheaf_of_rep (S : HUSite m) {F : PData A}
    (hF : PshLaw m S.cat F) (hv : ∀ c x, F.fib c x → HU m x)
    (hr : PRep m 2 F) : ∃ K : HUPresheaf S, K.code.read m = F := by
  obtain ⟨p, q, hp, hq⟩ := hr
  have L := S.theory.1.1.levels 2 le_rfl
  have hpU : HU m p := hu_exact_bin L.comp L.uc S.theory.1.1.ext1 hp
    (fun c x hx => ⟨hu_member2 S.objects_hu (hF.typedFib c x hx), hv c x hx⟩)
  have hqU : HU m q := by
    apply hu_exact_ter L.comp L.uc S.theory.1.1.ext1 hq
    intro u x y ha
    obtain ⟨c, d, hu, hx, hy⟩ := hF.typedAct u x y ha
    exact ⟨hu_member2 S.arrows_hu (graph_endpoints S.laws.1 hu.1).1,
      hv d x hx, hv c y hy⟩
  let K : PresheafCode A := ⟨p, q⟩
  have he : K.read m = F := readP_eq S.theory.1.2.1 hp hq
  refine ⟨⟨K, ⟨hpU, hqU, ?_, ?_, ?_⟩⟩, he⟩
  · change ExactBin m 2 p (K.read m).fib
    rw [he]
    exact hp
  · change ExactTer m 2 q (K.read m).act
    rw [he]
    exact hq
  · rw [he]
    exact hF

end MLEST.HUInfinity.Sheafification
