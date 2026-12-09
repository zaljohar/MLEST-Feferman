import MLEST.HUInfinity.SheafFiber
import MLEST.MRPPT.FiniteProducts
import MLEST.MRPPT.Equalizers

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory

variable {A : Type} {m : Membership A} {S : HUSite m}

noncomputable def huZero (S : HUSite m) : A := Classical.choose (hu_points S.theory)

theorem huZero_hu (S : HUSite m) : HU m (huZero S) := by
  obtain ⟨one, two, h, _⟩ := Classical.choose_spec (hu_points S.theory)
  exact h

theorem hu_terminal_code (S : HUSite m) :
    ∃ K : HUPresheaf S, K.code.read m = OneP m S.cat (huZero S) := by
  apply hu_presheaf_of_rep S (one_law S.laws (huZero S))
  · rintro c x ⟨_, rfl⟩
    exact huZero_hu S
  · have hp : ∃ p, ExactBin m 2 p (OneP m S.cat (huZero S)).fib := by
      apply fixed_comprehend (S.theory.2.1 2 le_rfl)
      fo_fixed
    have hq : ∃ q, ExactTer m 2 q (OneP m S.cat (huZero S)).act := by
      apply fixed_comprehend (S.theory.2.1 2 le_rfl)
      fo_fixed
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p, q, hp, hq⟩

noncomputable def huTerminal (S : HUSite m) : HUPresheaf S :=
  Classical.choose (hu_terminal_code S)

theorem huTerminal_read (S : HUSite m) :
    (huTerminal S).code.read m = OneP m S.cat (huZero S) :=
  Classical.choose_spec (hu_terminal_code S)

theorem hu_product_code (F G : HUPresheaf S) :
    ∃ K : HUPresheaf S, K.code.read m = ProdP m (F.code.read m) (G.code.read m) := by
  apply hu_presheaf_of_rep S
    (prod_law S.theory.1.1 S.theory.1.2.1 S.laws F.valid.law G.valid.law)
  · rintro c z ⟨x, y, hp, hx, hy⟩
    have L := S.theory.1.1.levels 2 le_rfl
    exact hu_pair L.comp L.uc S.theory.1.1.ext1
      (presheaf_value_hu F.valid hx) (presheaf_value_hu G.valid hy) hp
  · have hp : ∃ p, ExactBin m 2 p (ProdP m (F.code.read m) (G.code.read m)).fib := by
      apply fixed_comprehend (S.theory.2.1 2 le_rfl)
      fo_fixed
    have hq : ∃ q, ExactTer m 2 q (ProdP m (F.code.read m) (G.code.read m)).act := by
      apply fixed_comprehend (S.theory.2.1 2 le_rfl)
      fo_fixed
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p, q, hp, hq⟩

noncomputable def huProduct (F G : HUPresheaf S) : HUPresheaf S :=
  Classical.choose (hu_product_code F G)

theorem huProduct_read (F G : HUPresheaf S) :
    (huProduct F G).code.read m = ProdP m (F.code.read m) (G.code.read m) :=
  Classical.choose_spec (hu_product_code F G)

abbrev EqualizerData {F G : HUPresheaf S} (f g : F ⟶ G) : PData A :=
  SubP m S.cat (F.code.read m) (AgreeAt (Ter m 2 f.val) (Ter m 2 g.val))

theorem hu_equalizer_code {F G : HUPresheaf S} (f g : F ⟶ G) :
    ∃ K : HUPresheaf S, K.code.read m = EqualizerData f g := by
  apply hu_presheaf_of_rep S
    (subP_law S.laws F.valid.law
      (agreeAt_law G.valid.law f.property.law g.property.law).stable)
  · intro c x hx
    exact presheaf_value_hu F.valid hx.1
  · have hp : ∃ p, ExactBin m 2 p (EqualizerData f g).fib := by
      apply fixed_comprehend (S.theory.2.1 2 le_rfl)
      fo_fixed
    have hq : ∃ q, ExactTer m 2 q (EqualizerData f g).act := by
      apply fixed_comprehend (S.theory.2.1 2 le_rfl)
      fo_fixed
    obtain ⟨p, hp⟩ := hp
    obtain ⟨q, hq⟩ := hq
    exact ⟨p, q, hp, hq⟩

noncomputable def huEqualizer {F G : HUPresheaf S} (f g : F ⟶ G) : HUPresheaf S :=
  Classical.choose (hu_equalizer_code f g)

theorem huEqualizer_read {F G : HUPresheaf S} (f g : F ⟶ G) :
    (huEqualizer f g).code.read m = EqualizerData f g :=
  Classical.choose_spec (hu_equalizer_code f g)

noncomputable def huToTerminal (F : HUPresheaf S) : F ⟶ huTerminal S :=
  huHomOfRelation (ToOne (F.code.read m) (huZero S))
    (by rw [huTerminal_read]; exact toOne_law S.laws F.valid.law (huZero S))
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huToTerminal_read (F : HUPresheaf S) (c x y : A) :
    Ter m 2 (huToTerminal F).val c x y ↔ (F.code.read m).fib c x ∧ y = huZero S :=
  huHomOfRelation_read _ _ _ c x y

noncomputable def huFst (F G : HUPresheaf S) : huProduct F G ⟶ F :=
  huHomOfRelation (FstN m (F.code.read m) (G.code.read m))
    (by rw [huProduct_read]; exact fstN_law S.laws F.valid.law G.valid.law)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huFst_read (F G : HUPresheaf S) (c p x : A) :
    Ter m 2 (huFst F G).val c p x ↔
      ∃ y, Pair1 m x y p ∧ (F.code.read m).fib c x ∧ (G.code.read m).fib c y :=
  huHomOfRelation_read _ _ _ c p x

noncomputable def huSnd (F G : HUPresheaf S) : huProduct F G ⟶ G :=
  huHomOfRelation (SndN m (F.code.read m) (G.code.read m))
    (by rw [huProduct_read]; exact sndN_law S.laws F.valid.law G.valid.law)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huSnd_read (F G : HUPresheaf S) (c p y : A) :
    Ter m 2 (huSnd F G).val c p y ↔
      ∃ x, Pair1 m x y p ∧ (F.code.read m).fib c x ∧ (G.code.read m).fib c y :=
  huHomOfRelation_read _ _ _ c p y

noncomputable def huProdLift {X F G : HUPresheaf S} (f : X ⟶ F) (g : X ⟶ G) :
    X ⟶ huProduct F G :=
  huHomOfRelation (PairN m (Ter m 2 f.val) (Ter m 2 g.val))
    (by rw [huProduct_read]; exact pairN_law S.theory.1.1 S.theory.1.2.1 S.laws
          f.property.law g.property.law)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huProdLift_read {X F G : HUPresheaf S} (f : X ⟶ F) (g : X ⟶ G) (c x p : A) :
    Ter m 2 (huProdLift f g).val c x p ↔
      ∃ y z, Ter m 2 f.val c x y ∧ Ter m 2 g.val c x z ∧ Pair1 m y z p :=
  huHomOfRelation_read _ _ _ c x p

theorem huEqualizerIncl_law {F G : HUPresheaf S} (f g : F ⟶ G) :
    NatLaw m S.cat ((huEqualizer f g).code.read m) (F.code.read m)
      (IdN ((huEqualizer f g).code.read m)) := by
  constructor
  · rintro c x y ⟨hx, rfl⟩
    exact ⟨hx, (huEqualizer_read f g ▸ hx).1⟩
  · exact (idN_law S.laws (huEqualizer f g).valid.law).total
  · rintro c d u x x' y y' hu hx ⟨_, he⟩ hy
    subst y
    have hx' : (F.code.read m).act u x x' := (huEqualizer_read f g ▸ hx).1
    exact ⟨(act_output S.laws (huEqualizer f g).valid.law hu hx).2,
      act_unique F.valid.law hy hx'⟩

noncomputable def huEqualizerIncl {F G : HUPresheaf S} (f g : F ⟶ G) :
    huEqualizer f g ⟶ F :=
  huHomOfRelation (IdN ((huEqualizer f g).code.read m)) (huEqualizerIncl_law f g)
    (by apply fixed_comprehend (S.theory.2.1 2 le_rfl); fo_fixed)

theorem huEqualizerIncl_read {F G : HUPresheaf S} (f g : F ⟶ G) (c x y : A) :
    Ter m 2 (huEqualizerIncl f g).val c x y ↔
      ((huEqualizer f g).code.read m).fib c x ∧ y = x :=
  huHomOfRelation_read _ _ _ c x y

end MLEST.HUInfinity.Sheafification
