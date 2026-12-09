import MLEST.HUInfinity.SheafPlusLeftExact
import MLEST.HUInfinity.SheafAdjunction

/-!
# The represented plus functor and its comparison with sheafification

The object and morphism labels are chosen only from the previously proved
construction results. Identity, composition, unit naturality, and the
double-plus reflection comparison are proved from their exact readouts.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory

variable {A : Type} {m : Membership A} {S : HUSite m}

structure PlusChoice (F : HUPresheaf S) where
  M : A
  r : A
  q : A
  p : A
  plus : HUPresheaf S
  H : PlusObjectOn m S.cat S.topology F.code M r q p
  read : plus.code.read m = PlusData m S.cat M p

theorem plusChoice_nonempty (F : HUPresheaf S) : Nonempty (PlusChoice F) := by
  obtain ⟨M, r, q, p, G, H, HG, hread⟩ := hu_plus_presheaf S.theory S.laws
    S.objects_hu S.arrows_hu S.topology_laws F.valid
  exact ⟨⟨M, r, q, p, ⟨G, HG⟩, H, hread⟩⟩

noncomputable def plusChoice (F : HUPresheaf S) : PlusChoice F :=
  Classical.choice (plusChoice_nonempty F)

noncomputable def huPlus (F : HUPresheaf S) : HUPresheaf S :=
  (plusChoice F).plus

theorem huPlus_read (F : HUPresheaf S) :
    (huPlus F).code.read m = PlusData m S.cat (plusChoice F).M (plusChoice F).p :=
  (plusChoice F).read

theorem hu_plus_map_exists {F G : HUPresheaf S} (f : F ⟶ G) :
    ∃ k : huPlus F ⟶ huPlus G, ∀ c e a, Ter m 2 k.val c e a ↔
      PlusMap m S.cat f.val (plusChoice F).M (plusChoice F).p
        (plusChoice G).M (plusChoice G).p c e a := by
  obtain ⟨k, Hk, read⟩ := hu_plus_map_code S.theory S.laws S.objects_hu S.arrows_hu
    S.topology_laws F.valid G.valid f.property (plusChoice F).H (plusChoice G).H
    (huPlus_read F) (huPlus_read G)
  exact ⟨⟨k, Hk⟩, read⟩

noncomputable def huPlusMap {F G : HUPresheaf S} (f : F ⟶ G) : huPlus F ⟶ huPlus G :=
  Classical.choose (hu_plus_map_exists f)

theorem huPlusMap_read {F G : HUPresheaf S} (f : F ⟶ G) (c e a : A) :
    Ter m 2 (huPlusMap f).val c e a ↔
      PlusMap m S.cat f.val (plusChoice F).M (plusChoice F).p
        (plusChoice G).M (plusChoice G).p c e a :=
  Classical.choose_spec (hu_plus_map_exists f) c e a

theorem huPlusMap_id (F : HUPresheaf S) : huPlusMap (𝟙 F) = 𝟙 (huPlus F) := by
  apply hu_hom_ext
  intro c e a
  rw [huPlusMap_read, hu_id_read]
  constructor
  · intro h
    refine ⟨?_, (plus_map_identity S.theory (plusChoice F).H (hu_id_read F) h).symm⟩
    rw [huPlus_read]
    exact (plus_map_typed h).1
  · rintro ⟨he, hae⟩
    subst a
    rw [huPlus_read] at he
    obtain ⟨a, ha, _⟩ := plus_map_total S.theory S.laws S.arrows_hu F.valid F.valid
      (𝟙 F : F ⟶ F).property (plusChoice F).H (plusChoice F).H he
    have hea : e = a := plus_map_identity S.theory (plusChoice F).H (hu_id_read F) ha
    exact hea.symm ▸ ha

theorem huPlusMap_comp {F G B : HUPresheaf S} (f : F ⟶ G) (g : G ⟶ B) :
    huPlusMap (f ≫ g) = huPlusMap f ≫ huPlusMap g := by
  apply hu_hom_ext
  intro c e a
  rw [huPlusMap_read, hu_comp_read]
  simp only [huPlusMap_read]
  exact plus_map_comp_iff S.theory S.laws S.arrows_hu F.valid G.valid B.valid
    f.property g.property (plusChoice F).H (plusChoice G).H (plusChoice B).H
    (hu_comp_read f g) c e a

noncomputable def huPlusFunctor (S : HUSite m) : HUPresheaf S ⥤ HUPresheaf S where
  obj := huPlus
  map := huPlusMap
  map_id := huPlusMap_id
  map_comp := huPlusMap_comp

theorem hu_plus_unit_exists (F : HUPresheaf S) :
    ∃ eta : F ⟶ huPlus F, ∀ c x e, Ter m 2 eta.val c x e ↔
      PlusUnit m S.cat F.code (plusChoice F).M (plusChoice F).p c x e := by
  obtain ⟨eta, Heta, read⟩ := hu_plus_unit S.theory S.laws S.objects_hu S.arrows_hu
    S.topology_laws F.valid (plusChoice F).H (huPlus_read F)
  exact ⟨⟨eta, Heta⟩, read⟩

noncomputable def huPlusUnit (F : HUPresheaf S) : F ⟶ huPlus F :=
  Classical.choose (hu_plus_unit_exists F)

theorem huPlusUnit_read (F : HUPresheaf S) (c x e : A) :
    Ter m 2 (huPlusUnit F).val c x e ↔
      PlusUnit m S.cat F.code (plusChoice F).M (plusChoice F).p c x e :=
  Classical.choose_spec (hu_plus_unit_exists F) c x e

theorem huPlusUnit_naturality {F G : HUPresheaf S} (f : F ⟶ G) :
    huPlusUnit F ≫ huPlusMap f = f ≫ huPlusUnit G := by
  apply hu_hom_ext
  intro c x a
  simp only [hu_comp_read, huPlusMap_read, huPlusUnit_read]
  constructor
  · rintro ⟨e, he, hmap⟩
    obtain ⟨y, hxy, _⟩ := f.property.law.total c x he.1
    obtain ⟨a', ha'⟩ := plus_unit_exists S.theory S.laws S.arrows_hu S.topology_laws
      G.valid (plusChoice G).H (f.property.law.typed c x y hxy).2
    have hmap' := plus_map_on_unit S.theory S.laws F.valid G.valid f.property
      (plusChoice F).H he ha' hxy
    have haa : a' = a := plus_map_unique S.theory (plusChoice F).H (plusChoice G).H hmap' hmap
    exact ⟨y, hxy, haa ▸ ha'⟩
  · rintro ⟨y, hxy, ha⟩
    obtain ⟨e, he⟩ := plus_unit_exists S.theory S.laws S.arrows_hu S.topology_laws
      F.valid (plusChoice F).H (f.property.law.typed c x y hxy).1
    exact ⟨e, he, plus_map_on_unit S.theory S.laws F.valid G.valid f.property
      (plusChoice F).H he ha hxy⟩

noncomputable def huPlusUnitNat (S : HUSite m) : 𝟭 (HUPresheaf S) ⟶ huPlusFunctor S where
  app := huPlusUnit
  naturality := by intro F G f; exact (huPlusUnit_naturality f).symm

noncomputable def huDoublePlusFunctor (S : HUSite m) : HUPresheaf S ⥤ HUPresheaf S :=
  huPlusFunctor S ⋙ huPlusFunctor S

noncomputable def huDoublePlusUnit (F : HUPresheaf S) : F ⟶ huPlus (huPlus F) :=
  huPlusUnit F ≫ huPlusUnit (huPlus F)

theorem huDoublePlusUnit_naturality {F G : HUPresheaf S} (f : F ⟶ G) :
    huDoublePlusUnit F ≫ huPlusMap (huPlusMap f) = f ≫ huDoublePlusUnit G := by
  unfold huDoublePlusUnit
  rw [Category.assoc, huPlusUnit_naturality, ← Category.assoc,
    huPlusUnit_naturality, Category.assoc]

theorem huDoublePlus_isSheaf (F : HUPresheaf S) :
    IsSheaf m S.cat S.topology (huPlus (huPlus F)).code :=
  plus_isSheaf_of_separated S.theory S.laws S.arrows_hu S.topology_laws
    (huPlus F).valid (plusChoice (huPlus F)).H (huPlus_read (huPlus F))
    (plus_isSeparated S.theory S.laws S.arrows_hu S.topology_laws
      F.valid (plusChoice F).H (huPlus_read F))

noncomputable def huDoublePlusSheaf (F : HUPresheaf S) : HUSheaf S :=
  ⟨huPlus (huPlus F), huDoublePlus_isSheaf F⟩

/-- The proved plus universal property, packaged on the literal coded homs. -/
theorem huPlusUniversal (F : HUPresheaf S) (B : HUSheaf S) (f : F ⟶ B.obj) :
    ∃! g : huPlus F ⟶ B.obj, huPlusUnit F ≫ g = f := by
  obtain ⟨g, hg, unique⟩ := plus_universal S.theory S.laws S.objects_hu S.arrows_hu
    S.topology_laws F.valid B.obj.valid B.property f.property (plusChoice F).H
    (huPlus_read F) (huPlusUnit_read F)
  let g' : huPlus F ⟶ B.obj := ⟨g, hg.1⟩
  refine ⟨g', (hu_composite_iff (huPlusUnit F) g' f).mp hg.2, ?_⟩
  intro k hk
  apply Subtype.ext
  exact unique k.val ⟨k.property, (hu_composite_iff (huPlusUnit F) k f).mpr hk⟩

theorem huDoublePlusUniversal (F : HUPresheaf S) (B : HUSheaf S) (f : F ⟶ B.obj) :
    ∃! g : huPlus (huPlus F) ⟶ B.obj, huDoublePlusUnit F ≫ g = f := by
  obtain ⟨g, hg, unique₁⟩ := huPlusUniversal F B f
  obtain ⟨h, hh, unique₂⟩ := huPlusUniversal (huPlus F) B g
  refine ⟨h, ?_, ?_⟩
  · change (huPlusUnit F ≫ huPlusUnit (huPlus F)) ≫ h = f
    rw [Category.assoc, hh, hg]
  · intro k hk
    have hfirst : huPlusUnit F ≫ (huPlusUnit (huPlus F) ≫ k) = f := by
      simpa only [huDoublePlusUnit, Category.assoc] using hk
    exact unique₂ k (unique₁ (huPlusUnit (huPlus F) ≫ k) hfirst)

theorem huDoublePlus_hom_ext {F : HUPresheaf S} {B : HUSheaf S}
    {f g : huPlus (huPlus F) ⟶ B.obj}
    (h : huDoublePlusUnit F ≫ f = huDoublePlusUnit F ≫ g) : f = g := by
  obtain ⟨k, _hk, unique⟩ := huDoublePlusUniversal F B (huDoublePlusUnit F ≫ g)
  exact (unique f h).trans (unique g rfl).symm

noncomputable def huDoublePlusToReflection (F : HUPresheaf S) :
    huPlus (huPlus F) ⟶ (reflectedSheaf F).obj :=
  Classical.choose (huDoublePlusUniversal F (reflectedSheaf F) (reflectionUnit F))

theorem huDoublePlusToReflection_fac (F : HUPresheaf S) :
    huDoublePlusUnit F ≫ huDoublePlusToReflection F = reflectionUnit F :=
  (Classical.choose_spec (huDoublePlusUniversal F (reflectedSheaf F) (reflectionUnit F))).1

noncomputable def huReflectionToDoublePlus (F : HUPresheaf S) :
    (reflectedSheaf F).obj ⟶ huPlus (huPlus F) :=
  (reflectionLift (G := huDoublePlusSheaf F) (huDoublePlusUnit F)).hom

theorem huReflectionToDoublePlus_fac (F : HUPresheaf S) :
    reflectionUnit F ≫ huReflectionToDoublePlus F = huDoublePlusUnit F :=
  reflectionLift_fac (G := huDoublePlusSheaf F) (huDoublePlusUnit F)

noncomputable def huDoublePlusReflectionIsoObj (F : HUPresheaf S) :
    huPlus (huPlus F) ≅ (reflectedSheaf F).obj where
  hom := huDoublePlusToReflection F
  inv := huReflectionToDoublePlus F
  hom_inv_id := by
    apply huDoublePlus_hom_ext (B := huDoublePlusSheaf F)
    change huDoublePlusUnit F ≫ (huDoublePlusToReflection F ≫ huReflectionToDoublePlus F) =
      huDoublePlusUnit F ≫ 𝟙 (huPlus (huPlus F))
    rw [← Category.assoc, huDoublePlusToReflection_fac,
      huReflectionToDoublePlus_fac, Category.comp_id]
  inv_hom_id := by
    obtain ⟨k, _hk, unique⟩ := reflectionUniversal F (reflectedSheaf F) (reflectionUnit F)
    have hh : reflectionUnit F ≫
        (huReflectionToDoublePlus F ≫ huDoublePlusToReflection F) = reflectionUnit F := by
      rw [← Category.assoc, huReflectionToDoublePlus_fac, huDoublePlusToReflection_fac]
    exact (unique _ hh).trans (unique _ (Category.comp_id _)).symm

/-- The arbitrary reflection chosen from the existence theorem is
naturally isomorphic to the actual plus construction applied twice. -/
noncomputable def huDoublePlusReflectionIso (S : HUSite m) :
    huDoublePlusFunctor S ≅ sheafificationFunctor S ⋙ sheafInclusion S :=
  NatIso.ofComponents huDoublePlusReflectionIsoObj (by
    intro F G f
    change huPlusMap (huPlusMap f) ≫ huDoublePlusToReflection G =
      huDoublePlusToReflection F ≫ (reflectionMap f).hom
    apply huDoublePlus_hom_ext (B := reflectedSheaf G)
    rw [← Category.assoc, huDoublePlusUnit_naturality, Category.assoc,
      huDoublePlusToReflection_fac, ← Category.assoc, huDoublePlusToReflection_fac,
      reflectionMap_fac])

end MLEST.HUInfinity.Sheafification
