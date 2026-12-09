import MLEST.HUInfinity.SheafFiniteLimits

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory CategoryTheory.Limits

variable {A : Type} {m : Membership A} {S : HUSite m}

/-- A represented morphism whose fiber maps are bijective has a represented
inverse: its graph is the original finite graph with the last coordinates exchanged. -/
theorem hu_iso_of_bijective {F G : HUPresheaf S} (f : F ⟶ G)
    (h : ∀ c, Function.Bijective (homApp f c)) : IsIso f := by
  let t : NRel A := fun c y x => Ter m 2 f.val c x y
  have ht : NatLaw m S.cat (G.code.read m) (F.code.read m) t := by
    constructor
    · intro c y x ht
      exact (f.property.law.typed c x y ht).symm
    · intro c y hy
      obtain ⟨x, hx⟩ := (h c).surjective ⟨y, hy⟩
      have hxy := (homApp_eq_iff f c x ⟨y, hy⟩).mp hx
      refine ⟨x.val, hxy, ?_⟩
      intro x' hx'
      let xx : Fiber F c := ⟨x', (f.property.law.typed c x' y hx').1⟩
      have ex : homApp f c xx = homApp f c x :=
        ((homApp_eq_iff f c xx ⟨y, hy⟩).mpr hx').trans hx.symm
      exact congrArg Subtype.val ((h c).injective ex)
    · intro c d u y y' x x' hu hyy' hxy hxx'
      exact f.property.law.natural c d u x x' y y' hu hxx' hxy hyy'
  have hr : NRep m 2 t := by
    apply fixed_comprehend (S.theory.2.1 2 le_rfl)
    fo_fixed
  let g := huHomOfRelation t ht hr
  have hfg : f ≫ g = 𝟙 F := by
    apply hu_hom_ext
    intro c x y
    rw [hu_comp_read, hu_id_read]
    constructor
    · rintro ⟨z, hxz, hzy⟩
      have hyz : Ter m 2 f.val c y z := (huHomOfRelation_read t ht hr c z y).mp hzy
      have hx := (f.property.law.typed c x z hxz).1
      have hy := (f.property.law.typed c y z hyz).1
      have hz := (f.property.law.typed c x z hxz).2
      have e := (h c).injective
        (((homApp_eq_iff f c ⟨y, hy⟩ ⟨z, hz⟩).mpr hyz).trans
          ((homApp_eq_iff f c ⟨x, hx⟩ ⟨z, hz⟩).mpr hxz).symm)
      exact ⟨hx, congrArg Subtype.val e⟩
    · rintro ⟨hx, he⟩
      subst y
      obtain ⟨z, hz, _⟩ := f.property.law.total c x hx
      exact ⟨z, hz, (huHomOfRelation_read t ht hr c z x).mpr hz⟩
  have hgf : g ≫ f = 𝟙 G := by
    apply hu_hom_ext
    intro c x y
    rw [hu_comp_read, hu_id_read]
    constructor
    · rintro ⟨z, hxz, hzy⟩
      have hzx : Ter m 2 f.val c z x := (huHomOfRelation_read t ht hr c x z).mp hxz
      exact ⟨(f.property.law.typed c z x hzx).2, nat_unique f.property.law hzy hzx⟩
    · rintro ⟨hx, he⟩
      subst y
      obtain ⟨z, hz, _⟩ := g.property.law.total c x hx
      exact ⟨z, hz, (huHomOfRelation_read t ht hr c x z).mp hz⟩
  exact ⟨⟨g, hfg, hgf⟩⟩

/-- Monomorphisms are injective on every represented fiber. The proof uses
the actual represented kernel pair, so no unrepresented generalized element
or external natural transformation is introduced. -/
theorem mono_fiber_injective {F G : HUPresheaf S} (f : F ⟶ G) [Mono f]
    (c : A) : Function.Injective (homApp f c) := by
  intro x y hxy
  let f₁ := huFst F F ≫ f
  let f₂ := huSnd F F ≫ f
  let K := huEqualizer f₁ f₂
  let k₁ : K ⟶ F := huEqualizerIncl f₁ f₂ ≫ huFst F F
  let k₂ : K ⟶ F := huEqualizerIncl f₁ f₂ ≫ huSnd F F
  have hk : k₁ = k₂ := (cancel_mono f).mp (by
    change (huEqualizerIncl f₁ f₂ ≫ huFst F F) ≫ f =
      (huEqualizerIncl f₁ f₂ ≫ huSnd F F) ≫ f
    simpa only [Category.assoc] using huEqualizer_condition f₁ f₂)
  obtain ⟨p, hp⟩ := exists_pair S.theory.1.2.1 x.val y.val
  have hpf : ((huProduct F F).code.read m).fib c p := by
    rw [huProduct_read]
    exact ⟨x.val, y.val, hp, x.property, y.property⟩
  have hx : Ter m 2 (huFst F F).val c p x.val :=
    (huFst_read F F c p x.val).mpr ⟨y.val, hp, x.property, y.property⟩
  have hy : Ter m 2 (huSnd F F).val c p y.val :=
    (huSnd_read F F c p y.val).mpr ⟨x.val, hp, x.property, y.property⟩
  have hpk : (K.code.read m).fib c p := by
    change ((huEqualizer f₁ f₂).code.read m).fib c p
    rw [huEqualizer_read]
    refine ⟨hpf, (homApp f c x).val, ?_, ?_⟩
    · exact (hu_comp_read (huFst F F) f c p _).mpr ⟨x.val, hx, homApp_spec f c x⟩
    · exact (hu_comp_read (huSnd F F) f c p _).mpr
        ⟨y.val, hy, (homApp_eq_iff f c y (homApp f c x)).mp hxy.symm⟩
  have hj : Ter m 2 (huEqualizerIncl f₁ f₂).val c p p :=
    (huEqualizerIncl_read f₁ f₂ c p p).mpr ⟨hpk, rfl⟩
  have hk₁ : homApp k₁ c ⟨p, hpk⟩ = x :=
    (homApp_eq_iff k₁ c ⟨p, hpk⟩ x).mpr
      ((hu_comp_read _ _ c p x.val).mpr ⟨p, hj, hx⟩)
  have hk₂ : homApp k₂ c ⟨p, hpk⟩ = y :=
    (homApp_eq_iff k₂ c ⟨p, hpk⟩ y).mpr
      ((hu_comp_read _ _ c p y.val).mpr ⟨p, hj, hy⟩)
  exact hk₁.symm.trans ((congrArg (fun k => homApp k c ⟨p, hpk⟩) hk).trans hk₂)

theorem hu_mono_of_fiber_injective {F G : HUPresheaf S} (f : F ⟶ G)
    (h : ∀ c, Function.Injective (homApp f c)) : Mono f where
  right_cancellation a b he := by
    apply hom_ext_app
    intro c x
    apply h c
    simpa only [homApp_comp] using congrArg (fun k => homApp k c x) he

theorem huTerminal_sheaf (S : HUSite m) :
    IsSheaf m S.cat S.topology (huTerminal S).code := by
  intro c s q hc Hq
  have hc' := (cover_typed S.topology_laws hc).1
  have hx : ((huTerminal S).code.read m).fib c (huZero S) := by
    rw [huTerminal_read]
    exact ⟨hc', rfl⟩
  refine ⟨huZero S, ⟨hx, ?_⟩, ?_⟩
  · intro u y hu hy
    obtain ⟨_, d, hdu, hfy⟩ := matching_read_typed Hq hy
    have he : y = huZero S := (huTerminal_read S ▸ hfy).2
    rw [huTerminal_read]
    exact ⟨⟨d, c, hdu⟩, rfl, he⟩
  · intro y hy
    exact (huTerminal_read S ▸ hy.1).2

noncomputable def huSheafTerminal (S : HUSite m) : HUSheaf S :=
  ⟨huTerminal S, huTerminal_sheaf S⟩

noncomputable def huSheafToTerminal (F : HUSheaf S) : F ⟶ huSheafTerminal S :=
  ObjectProperty.homMk (huToTerminal F.obj)

noncomputable def huSheafTerminal_isTerminal (S : HUSite m) :
    IsTerminal (huSheafTerminal S) :=
  IsTerminal.ofUniqueHom huSheafToTerminal (fun F f => by
    apply ObjectProperty.hom_ext
    exact huToTerminal_unique F.obj f.hom)

theorem sheaf_mono_fiber_injective {F G : HUSheaf S} (f : F ⟶ G) [Mono f]
    (c : A) : Function.Injective (homApp f.hom c) := by
  haveI : Mono f.hom := by
    change Mono ((sheafInclusion S).map f)
    infer_instance
  exact mono_fiber_injective f.hom c

end MLEST.HUInfinity.Sheafification
