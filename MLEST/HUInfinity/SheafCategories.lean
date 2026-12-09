import MLEST.HUInfinity.Sheafification
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Categories of actual represented HU presheaves and sheaves

Objects carry the original finite tuples of graph labels. Every morphism
is one actual label satisfying `NaturalCode`; morphisms are not replaced
by arbitrary external functions on fibers. Classical choice below chooses
the already proved identity and composite labels in the metatheory.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- A represented internal HU site, with its already established ambient
theory and category/topology laws. -/
structure HUSite (m : Membership A) where
  theory : UnlimitedTheory m
  cat : CatFields A
  laws : CatLaws m cat
  objects_hu : HU m cat.objects
  arrows_hu : HU m cat.arrows
  topology : A
  topology_laws : TopologyOn m cat topology

/-- An object of the external category of represented internal HU
presheaves. This does not assert an HU container of all presheaves. -/
structure HUPresheaf (S : HUSite m) where
  code : PresheafCode A
  valid : PresheafOn m S.cat code

variable {S : HUSite m}

/-- A morphism is exactly one original carrier label with the natural-map
certificate; equality is equality of these literal labels. -/
abbrev CodedHom (F G : HUPresheaf S) :=
  { n : A // NaturalCode m S.cat F.code G.code n }

/-- The represented identity graph, constructed using the existing
fixed-container comprehension scheme. -/
theorem hu_natural_identity (U : UnlimitedTheory m) {C : CatFields A}
    (L : CatLaws m C) (hC0 : HU m C.objects) {F : PresheafCode A}
    (HF : PresheafOn m C F) :
    ∃ n, NaturalCode m C F F n ∧
      ∀ c x y, Ter m 2 n c x y ↔ (F.read m).fib c x ∧ y = x := by
  have L2 := U.1.1.levels 2 le_rfl
  have Hn : ∃ n, ExactTer m 2 n (IdN (F.read m)) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨n, hn⟩ := Hn
  have hnu : HU m n := by
    apply hu_exact_ter L2.comp L2.uc U.1.1.ext1 hn
    rintro c x y ⟨hx, hy⟩
    subst y
    exact ⟨hu_member2 hC0 (HF.law.typedFib c x hx),
      presheaf_value_hu HF hx, presheaf_value_hu HF hx⟩
  have read : ∀ c x y, Ter m 2 n c x y ↔ IdN (F.read m) c x y :=
    ter_read U.1.2.1 hn
  have eq : Ter m 2 n = IdN (F.read m) := by
    funext c x y
    exact propext (read c x y)
  refine ⟨n, ⟨hnu, ?_, ?_⟩, read⟩
  · rw [eq]
    exact hn
  · rw [eq]
    exact idN_law L HF.law

noncomputable def codedIdentity (F : HUPresheaf S) : CodedHom F F :=
  ⟨Classical.choose (hu_natural_identity S.theory S.laws S.objects_hu F.valid),
    (Classical.choose_spec
      (hu_natural_identity S.theory S.laws S.objects_hu F.valid)).1⟩

theorem codedIdentity_read (F : HUPresheaf S) (c x y : A) :
    Ter m 2 (codedIdentity F).val c x y ↔
      (F.code.read m).fib c x ∧ y = x :=
  (Classical.choose_spec
    (hu_natural_identity S.theory S.laws S.objects_hu F.valid)).2 c x y

noncomputable def codedComp {F G H : HUPresheaf S}
    (f : CodedHom F G) (g : CodedHom G H) : CodedHom F H :=
  ⟨Classical.choose (hu_natural_composite S.theory S.laws S.objects_hu
      F.valid G.valid H.valid f.property g.property),
    (Classical.choose_spec (hu_natural_composite S.theory S.laws S.objects_hu
      F.valid G.valid H.valid f.property g.property)).1⟩

theorem codedComp_read {F G H : HUPresheaf S}
    (f : CodedHom F G) (g : CodedHom G H) (c x z : A) :
    Ter m 2 (codedComp f g).val c x z ↔
      ∃ y, Ter m 2 f.val c x y ∧ Ter m 2 g.val c y z :=
  (Classical.choose_spec (hu_natural_composite S.theory S.laws S.objects_hu
    F.valid G.valid H.valid f.property g.property)).2 c x z

theorem codedHom_ext {F G : HUPresheaf S} {f g : CodedHom F G}
    (h : ∀ c x y, Ter m 2 f.val c x y ↔ Ter m 2 g.val c x y) : f = g := by
  apply Subtype.ext
  exact natural_code_ext S.theory f.property g.property h

noncomputable instance huPresheafCategory (S : HUSite m) : Category (HUPresheaf S) where
  Hom := CodedHom
  id := codedIdentity
  comp := codedComp
  id_comp := by
    intro F G f
    apply codedHom_ext
    intro c x y
    rw [codedComp_read]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have eq : z = x := ((codedIdentity_read F c x z).mp hz).2
      exact eq ▸ hzy
    · intro hxy
      exact ⟨x, (codedIdentity_read F c x x).mpr
        ⟨(f.property.law.typed c x y hxy).1, rfl⟩, hxy⟩
  comp_id := by
    intro F G f
    apply codedHom_ext
    intro c x y
    rw [codedComp_read]
    constructor
    · rintro ⟨z, hxz, hz⟩
      have eq : y = z := ((codedIdentity_read G c z y).mp hz).2
      exact eq.symm ▸ hxz
    · intro hxy
      exact ⟨y, hxy, (codedIdentity_read G c y y).mpr
        ⟨(f.property.law.typed c x y hxy).2, rfl⟩⟩
  assoc := by
    intro F G H I f g h
    apply codedHom_ext
    intro c x z
    simp only [codedComp_read]
    constructor
    · rintro ⟨y, ⟨w, hxw, hwy⟩, hyz⟩
      exact ⟨w, hxw, y, hwy, hyz⟩
    · rintro ⟨w, hxw, y, hwy, hyz⟩
      exact ⟨y, ⟨w, hxw, hwy⟩, hyz⟩

/-- Graph readout for the bundled categorical identity. -/
theorem hu_id_read (F : HUPresheaf S) (c x y : A) :
    Ter m 2 (𝟙 F : F ⟶ F).val c x y ↔ (F.code.read m).fib c x ∧ y = x :=
  codedIdentity_read F c x y

/-- Graph readout for bundled categorical composition. -/
theorem hu_comp_read {F G H : HUPresheaf S}
    (f : F ⟶ G) (g : G ⟶ H) (c x z : A) :
    Ter m 2 (f ≫ g).val c x z ↔
      ∃ y, Ter m 2 f.val c x y ∧ Ter m 2 g.val c y z :=
  codedComp_read f g c x z

/-- Categorical equality remains literal equality of the represented graphs. -/
theorem hu_hom_ext {F G : HUPresheaf S} {f g : F ⟶ G}
    (h : ∀ c x y, Ter m 2 f.val c x y ↔ Ter m 2 g.val c x y) : f = g :=
  codedHom_ext h

theorem hu_composite_iff {F G H : HUPresheaf S}
    (f : F ⟶ G) (g : G ⟶ H) (h : F ⟶ H) :
    CompositeCode m f.val g.val h.val ↔ f ≫ g = h := by
  constructor
  · intro he
    apply hu_hom_ext
    intro c x y
    exact (hu_comp_read f g c x y).trans (he c x y).symm
  · rintro rfl
    exact hu_comp_read f g

def sheafProperty (S : HUSite m) : ObjectProperty (HUPresheaf S) :=
  fun F => IsSheaf m S.cat S.topology F.code

/-- The full subcategory of represented HU presheaves satisfying the
represented internal sheaf condition. -/
abbrev HUSheaf (S : HUSite m) := (sheafProperty S).FullSubcategory

noncomputable abbrev sheafInclusion (S : HUSite m) : HUSheaf S ⥤ HUPresheaf S :=
  (sheafProperty S).ι

noncomputable def sheafInclusion_fullyFaithful (S : HUSite m) :
    (sheafInclusion S).FullyFaithful := (sheafProperty S).fullyFaithfulι

end MLEST.HUInfinity.Sheafification
