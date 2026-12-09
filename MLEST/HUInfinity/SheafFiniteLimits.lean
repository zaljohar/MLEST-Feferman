import MLEST.HUInfinity.SheafLimitData
import MLEST.HUInfinity.SheafAdjunction
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A} {S : HUSite m}

theorem huToTerminal_unique (F : HUPresheaf S) (f : F ⟶ huTerminal S) :
    f = huToTerminal F := by
  apply hu_hom_ext
  intro c x y
  rw [huToTerminal_read]
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := f.property.law.typed c x y h
    exact ⟨hx, (huTerminal_read S ▸ hy).2⟩
  · rintro ⟨hx, rfl⟩
    obtain ⟨z, hz, _⟩ := f.property.law.total c x hx
    have he : z = huZero S := (huTerminal_read S ▸
      (f.property.law.typed c x z hz).2).2
    exact he ▸ hz

noncomputable def huTerminal_isTerminal (S : HUSite m) : IsTerminal (huTerminal S) :=
  IsTerminal.ofUniqueHom huToTerminal huToTerminal_unique

@[simp] theorem huProdLift_fst {X F G : HUPresheaf S} (f : X ⟶ F) (g : X ⟶ G) :
    huProdLift f g ≫ huFst F G = f := by
  apply hu_hom_ext
  intro c x y
  rw [hu_comp_read]
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (huProdLift_read f g c x p).mp hp
    obtain ⟨z, hyz, _, _⟩ := (huFst_read F G c p y).mp hy
    exact (pair_coordinates hab hyz).1 ▸ ha
  · intro hy
    obtain ⟨z, hz, _⟩ := g.property.law.total c x (f.property.law.typed c x y hy).1
    obtain ⟨p, hp⟩ := exists_pair S.theory.1.2.1 y z
    exact ⟨p, (huProdLift_read f g c x p).mpr ⟨y, z, hy, hz, hp⟩,
      (huFst_read F G c p y).mpr ⟨z, hp,
        (f.property.law.typed c x y hy).2, (g.property.law.typed c x z hz).2⟩⟩

@[simp] theorem huProdLift_snd {X F G : HUPresheaf S} (f : X ⟶ F) (g : X ⟶ G) :
    huProdLift f g ≫ huSnd F G = g := by
  apply hu_hom_ext
  intro c x y
  rw [hu_comp_read]
  constructor
  · rintro ⟨p, hp, hy⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (huProdLift_read f g c x p).mp hp
    obtain ⟨z, hzy, _, _⟩ := (huSnd_read F G c p y).mp hy
    exact (pair_coordinates hab hzy).2 ▸ hb
  · intro hy
    obtain ⟨z, hz, _⟩ := f.property.law.total c x (g.property.law.typed c x y hy).1
    obtain ⟨p, hp⟩ := exists_pair S.theory.1.2.1 z y
    exact ⟨p, (huProdLift_read f g c x p).mpr ⟨z, y, hz, hy, hp⟩,
      (huSnd_read F G c p y).mpr ⟨z, hp,
        (f.property.law.typed c x z hz).2, (g.property.law.typed c x y hy).2⟩⟩

theorem huProduct_hom_ext {X F G : HUPresheaf S} {f g : X ⟶ huProduct F G}
    (h₁ : f ≫ huFst F G = g ≫ huFst F G)
    (h₂ : f ≫ huSnd F G = g ≫ huSnd F G) : f = g := by
  apply hom_ext_app
  intro c x
  have he₁ := congrArg (fun t => homApp t c x) h₁
  have he₂ := congrArg (fun t => homApp t c x) h₂
  simp only [homApp_comp] at he₁ he₂
  have p := Eq.mp (congrArg (fun D : PData A => D.fib c (homApp f c x).val)
    (huProduct_read F G)) (homApp f c x).property
  have q := Eq.mp (congrArg (fun D : PData A => D.fib c (homApp g c x).val)
    (huProduct_read F G)) (homApp g c x).property
  obtain ⟨a, b, hp, ha, hb⟩ := p
  obtain ⟨a', b', hq, ha', hb'⟩ := q
  have e₁ : a = a' := by
    have hpa := (homApp_eq_iff (huFst F G) c (homApp f c x) ⟨a, ha⟩).mpr
      ((huFst_read F G c _ a).mpr ⟨b, hp, ha, hb⟩)
    have hqa := (homApp_eq_iff (huFst F G) c (homApp g c x) ⟨a', ha'⟩).mpr
      ((huFst_read F G c _ a').mpr ⟨b', hq, ha', hb'⟩)
    exact congrArg Subtype.val (hpa.symm.trans (he₁.trans hqa))
  have e₂ : b = b' := by
    have hpb := (homApp_eq_iff (huSnd F G) c (homApp f c x) ⟨b, hb⟩).mpr
      ((huSnd_read F G c _ b).mpr ⟨a, hp, ha, hb⟩)
    have hqb := (homApp_eq_iff (huSnd F G) c (homApp g c x) ⟨b', hb'⟩).mpr
      ((huSnd_read F G c _ b').mpr ⟨a', hq, ha', hb'⟩)
    exact congrArg Subtype.val (hpb.symm.trans (he₂.trans hqb))
  subst a'
  subst b'
  exact Subtype.ext (pair_code_unique S.theory.1.1.ext1 hp hq)

noncomputable def huProduct_isLimit (F G : HUPresheaf S) :
    IsLimit (BinaryFan.mk (huFst F G) (huSnd F G)) :=
  BinaryFan.isLimitMk (fun s => huProdLift s.fst s.snd)
    (fun s => huProdLift_fst s.fst s.snd) (fun s => huProdLift_snd s.fst s.snd)
    (fun s t h₁ h₂ => huProduct_hom_ext
      (h₁.trans (huProdLift_fst s.fst s.snd).symm)
      (h₂.trans (huProdLift_snd s.fst s.snd).symm))

theorem huEqualizer_condition {F G : HUPresheaf S} (f g : F ⟶ G) :
    huEqualizerIncl f g ≫ f = huEqualizerIncl f g ≫ g := by
  apply hu_hom_ext
  intro c x y
  simp only [hu_comp_read, huEqualizerIncl_read]
  constructor
  · rintro ⟨z, ⟨hx, he⟩, h⟩
    subst z
    have hx' : (EqualizerData f g).fib c x := huEqualizer_read f g ▸ hx
    obtain ⟨w, hfw, hgw⟩ := hx'.2
    exact ⟨x, ⟨hx, rfl⟩, nat_unique f.property.law hfw h ▸ hgw⟩
  · rintro ⟨z, ⟨hx, he⟩, h⟩
    subst z
    have hx' : (EqualizerData f g).fib c x := huEqualizer_read f g ▸ hx
    obtain ⟨w, hfw, hgw⟩ := hx'.2
    exact ⟨x, ⟨hx, rfl⟩, nat_unique g.property.law hgw h ▸ hfw⟩

theorem hu_equalizing_value {X F G : HUPresheaf S} (f g : F ⟶ G)
    (h : X ⟶ F) (he : h ≫ f = h ≫ g) {c x y : A} (hxy : Ter m 2 h.val c x y) :
    AgreeAt (Ter m 2 f.val) (Ter m 2 g.val) c y := by
  obtain ⟨z, hfz, _⟩ := f.property.law.total c y (h.property.law.typed c x y hxy).2
  have hcz : Ter m 2 (h ≫ g).val c x z := he ▸
    (hu_comp_read h f c x z).mpr ⟨y, hxy, hfz⟩
  obtain ⟨y', hxy', hgz⟩ := (hu_comp_read h g c x z).mp hcz
  have e := nat_unique h.property.law hxy' hxy
  subst y'
  exact ⟨z, hfz, hgz⟩

def huEqualizerLift {X F G : HUPresheaf S} (f g : F ⟶ G)
    (h : X ⟶ F) (he : h ≫ f = h ≫ g) : X ⟶ huEqualizer f g :=
  ⟨h.val, h.property.hu, h.property.exact, by
    rw [huEqualizer_read]
    exact restrict_nat_target S.laws h.property.law
      (fun c x y hxy => hu_equalizing_value f g h he hxy)⟩

@[simp] theorem huEqualizerLift_read {X F G : HUPresheaf S} (f g : F ⟶ G)
    (h : X ⟶ F) (he : h ≫ f = h ≫ g) (c x y : A) :
    Ter m 2 (huEqualizerLift f g h he).val c x y ↔ Ter m 2 h.val c x y := Iff.rfl

theorem huEqualizer_comp_read {X F G : HUPresheaf S} (f g : F ⟶ G)
    (t : X ⟶ huEqualizer f g) (c x y : A) :
    Ter m 2 (t ≫ huEqualizerIncl f g).val c x y ↔ Ter m 2 t.val c x y := by
  rw [hu_comp_read]
  constructor
  · rintro ⟨z, hxz, hz⟩
    have e := ((huEqualizerIncl_read f g c z y).mp hz).2
    exact e.symm ▸ hxz
  · intro hxy
    exact ⟨y, hxy, (huEqualizerIncl_read f g c y y).mpr
      ⟨(t.property.law.typed c x y hxy).2, rfl⟩⟩

@[simp] theorem huEqualizerLift_fac {X F G : HUPresheaf S} (f g : F ⟶ G)
    (h : X ⟶ F) (he : h ≫ f = h ≫ g) :
    huEqualizerLift f g h he ≫ huEqualizerIncl f g = h := by
  apply hu_hom_ext
  intro c x y
  exact huEqualizer_comp_read f g _ c x y

theorem huEqualizer_hom_ext {X F G : HUPresheaf S} (f g : F ⟶ G)
    {t u : X ⟶ huEqualizer f g}
    (h : t ≫ huEqualizerIncl f g = u ≫ huEqualizerIncl f g) : t = u := by
  apply hu_hom_ext
  intro c x y
  exact (huEqualizer_comp_read f g t c x y).symm.trans
    (h ▸ huEqualizer_comp_read f g u c x y)

noncomputable def huEqualizer_isLimit {F G : HUPresheaf S} (f g : F ⟶ G) :
    IsLimit (Fork.ofι (huEqualizerIncl f g) (huEqualizer_condition f g)) :=
  Fork.IsLimit.mk _ (fun s => huEqualizerLift f g s.ι s.condition)
    (fun s => huEqualizerLift_fac f g s.ι s.condition)
    (fun s t ht => huEqualizer_hom_ext f g
      (ht.trans (huEqualizerLift_fac f g s.ι s.condition).symm))

instance huPresheaf_hasTerminal (S : HUSite m) : HasTerminal (HUPresheaf S) :=
  (huTerminal_isTerminal S).hasTerminal

instance huPresheaf_hasBinaryProducts (S : HUSite m) : HasBinaryProducts (HUPresheaf S) := by
  letI : ∀ {F G : HUPresheaf S}, HasLimit (pair F G) := fun {F G} =>
    HasLimit.mk ⟨BinaryFan.mk (huFst F G) (huSnd F G), huProduct_isLimit F G⟩
  exact hasBinaryProducts_of_hasLimit_pair _

instance huPresheaf_hasFiniteProducts (S : HUSite m) : HasFiniteProducts (HUPresheaf S) :=
  hasFiniteProducts_of_has_binary_and_terminal

instance huPresheaf_hasEqualizers (S : HUSite m) : HasEqualizers (HUPresheaf S) := by
  letI : ∀ {F G : HUPresheaf S} {f g : F ⟶ G}, HasLimit (parallelPair f g) := fun {F G f g} =>
    HasLimit.mk ⟨Fork.ofι (huEqualizerIncl f g) (huEqualizer_condition f g),
      huEqualizer_isLimit f g⟩
  exact hasEqualizers_of_hasLimit_parallelPair _

/-- Actual finite limits in the category of represented HU graphs. -/
instance huPresheaf_hasFiniteLimits (S : HUSite m) : HasFiniteLimits (HUPresheaf S) :=
  hasFiniteLimits_of_hasEqualizers_and_finite_products

/-- Reflectivity transports the ambient finite limits to the full sheaf subcategory. -/
instance huSheaf_hasFiniteLimits (S : HUSite m) : HasFiniteLimits (HUSheaf S) where
  out J _ _ := hasLimitsOfShape_of_reflective (sheafInclusion S)

/-- Choose the already constructed HU terminal and pair object as the
cartesian tensor; exponentials therefore use these literal product codes. -/
noncomputable instance huPresheaf_cartesian (S : HUSite m) :
    CartesianMonoidalCategory (HUPresheaf S) :=
  .ofChosenFiniteProducts ⟨_, huTerminal_isTerminal S⟩
    (fun F G => ⟨_, huProduct_isLimit F G⟩)

noncomputable instance huSheaf_cartesian (S : HUSite m) :
    CartesianMonoidalCategory (HUSheaf S) := .ofHasFiniteProducts

end MLEST.HUInfinity.Sheafification
