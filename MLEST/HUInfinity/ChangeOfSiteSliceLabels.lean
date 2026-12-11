import MLEST.HUInfinity.ChangeOfSiteTopologyComplete
import MLEST.HUInfinity.SheafFiber

/-!
# Change of site, Stage 8: grade-two labels for both slice directions

Let S be a represented HU site, F a represented presheaf on S, and
E = ∫ F its represented category-of-elements site (Stage 7).

1. A represented G on E has total fibers, restriction action, and
   projection graphs over S. Sections are TAGGED pairs (x,y), not y.
2. A represented natural map η : H ⟶ F determines fiber and restriction
   relations on E.

The six existence lemmas construct actual grade-two graph labels and
hereditary-uniformity witnesses. They DO NOT assert that the constructed
labels obey PshLaw/NatLaw, satisfy the sheaf condition, or yield a
categorical equivalence. Those are genuinely separate proof obligations.

All claims are source-level candidates pending Lean elaboration and kernel
checking. No new axioms or `sorry` are introduced here.
-/

namespace MLEST.HUInfinity.ChangeOfSite

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT
open MLEST.HUInfinity.Sheafification
open CategoryTheory

variable {A : Type} {m : Membership A}

/-- Section z over c is the tag (x,y), with x∈F(c) and y∈G(c,x).
The auxiliary o is the original primitive ordered-pair code (c,x). -/
def SliceTotalFiberRel (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (c z : A) : Prop :=
  ∃ x y o, Pair1 m x y z ∧ Pair1 m c x o ∧
    (F.code.read m).fib c x ∧ (G.code.read m).fib o y

/-- Restriction acts on both coordinates. The element arrow a is the
primitive code (u,x), where u is the original arrow and x is the target
section. This prevents collisions between different x-fibers. -/
def SliceTotalActionRel (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (u z z' : A) : Prop :=
  ∃ x y x' y' a,
    Pair1 m x y z ∧ Pair1 m x' y' z' ∧ Pair1 m u x a ∧
    (F.code.read m).act u x x' ∧ (G.code.read m).act a y y'

/-- Totalization carries a canonical natural transformation back to F,
whose graph is the first-coordinate projection. -/
def SliceTotalProjectionRel (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) (c z x : A) : Prop :=
  SliceTotalFiberRel S F G c z ∧ ∃ y, Pair1 m x y z

/-- Every tagged section of the total family has exactly one value under
its canonical projection to F. This uses only uniqueness of primitive
ordered-pair coordinates; it is independent of the Grothendieck topology. -/
theorem slice_total_projection_exists_unique (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c z : A} (hz : SliceTotalFiberRel S F G c z) :
    ∃! x, SliceTotalProjectionRel S F G c z x := by
  obtain ⟨x, y, o, hp, ho, hx, hy⟩ := hz
  refine ⟨x, ⟨⟨x, y, o, hp, ho, hx, hy⟩, y, hp⟩, ?_⟩
  intro x' h'
  obtain ⟨_, y', hp'⟩ := h'
  exact (pair_coordinates hp' hp).1

/-- The projection really lands in the original F-fiber. -/
theorem slice_total_projection_target (S : HUSite m)
    (F : HUPresheaf S) (G : HUPresheaf (categoryOfElementsSite S F))
    {c z x : A} (h : SliceTotalProjectionRel S F G c z x) :
    (F.code.read m).fib c x := by
  obtain ⟨⟨w, y, o, hp, _, hw, _⟩, y', hp'⟩ := h
  have he : w = x := (pair_coordinates hp hp').1
  exact he ▸ hw

/-- First-extension output of an existing slice arrow H → F at (c,x).
The element-object o is the pair (c,x). -/
def SliceFiberRel (S : HUSite m) {F H : HUPresheaf S}
    (η : H ⟶ F) (o y : A) : Prop :=
  ∃ c x, Pair1 m c x o ∧ (H.code.read m).fib c y ∧
    Ter m 2 η.val c y x

/-- Restriction in the fiber presheaf is the original action on H,
restricted to a fixed codomain section x along the element arrow (u,x). -/
def SliceFiberActionRel (S : HUSite m) {F H : HUPresheaf S}
    (η : H ⟶ F) (a y y' : A) : Prop :=
  ∃ u x c, Pair1 m u x a ∧ Graph2 m S.cat.target u c ∧
    Ter m 2 η.val c y x ∧ (H.code.read m).act u y y'

/-- The total-family fiber relation has a literal grade-two HU label. -/
theorem slice_total_fiber_label (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    ∃ p, HU m p ∧ ExactBin m 2 p (SliceTotalFiberRel S F G) := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨p, hp⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun z => ∃ c t, Pair1 m c t z ∧ SliceTotalFiberRel S F G c t)
    (by dsimp [SliceTotalFiberRel]; fo_fixed)
  refine ⟨p, ?_, hp⟩
  apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 hp
  intro c z hz
  obtain ⟨x, y, o, hpz, _, hx, hy⟩ := hz
  have hc : HU m c := hu_member2 S.objects_hu (F.valid.law.typedFib c x hx)
  have hzu : HU m z := hu_pair L.comp L.uc S.theory.1.1.ext1
    (presheaf_value_hu F.valid hx) (presheaf_value_hu G.valid hy) hpz
  exact ⟨hc, hzu⟩

/-- The total-family action likewise has a literal HU ternary label. -/
theorem slice_total_action_label (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    ∃ q, HU m q ∧ ExactTer m 2 q (SliceTotalActionRel S F G) := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨q, hq⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ u z z', Triple1 m u z z' t ∧
      SliceTotalActionRel S F G u z z')
    (by dsimp [SliceTotalActionRel]; fo_fixed)
  refine ⟨q, ?_, hq⟩
  apply hu_exact_ter L.comp L.uc S.theory.1.1.ext1 hq
  intro u z z' hz
  obtain ⟨x, y, x', y', a, hpz, hpz', _, hFx, hGy⟩ := hz
  obtain ⟨c, d, hu, hx, hx'⟩ := F.valid.law.typedAct u x x' hFx
  obtain ⟨e, f, hga, hy, hy'⟩ := G.valid.law.typedAct a y y' hGy
  have huU : HU m u :=
    hu_member2 S.arrows_hu (graph_endpoints S.laws.1 hu.1).1
  have hzU : HU m z := hu_pair L.comp L.uc S.theory.1.1.ext1
    (presheaf_value_hu F.valid hx) (presheaf_value_hu G.valid hy) hpz
  have hz'U : HU m z' := hu_pair L.comp L.uc S.theory.1.1.ext1
    (presheaf_value_hu F.valid hx') (presheaf_value_hu G.valid hy') hpz'
  exact ⟨huU, hzU, hz'U⟩

/-- The first-coordinate projection is also one HU ternary graph label. -/
theorem slice_total_projection_label (S : HUSite m) (F : HUPresheaf S)
    (G : HUPresheaf (categoryOfElementsSite S F)) :
    ∃ n, HU m n ∧ ExactTer m 2 n (SliceTotalProjectionRel S F G) := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨n, hn⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ c z x, Triple1 m c z x t ∧
      SliceTotalProjectionRel S F G c z x)
    (by dsimp [SliceTotalProjectionRel, SliceTotalFiberRel]; fo_fixed)
  refine ⟨n, ?_, hn⟩
  apply hu_exact_ter L.comp L.uc S.theory.1.1.ext1 hn
  intro c z x hn'
  obtain ⟨⟨w, y, o, hpz, _, hw, hy⟩, y', hpz'⟩ := hn'
  have hc : HU m c := hu_member2 S.objects_hu (F.valid.law.typedFib c w hw)
  have hz : HU m z := hu_pair L.comp L.uc S.theory.1.1.ext1
    (presheaf_value_hu F.valid hw) (presheaf_value_hu G.valid hy) hpz
  have hx : HU m x := (hu_pair_coordinates hz hpz').1
  exact ⟨hc, hz, hx⟩

/-- The inverse direction: HU grade-two code for the fiber object relation
associated with an already represented natural map η:H→F. -/
theorem slice_fiber_object_label (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    ∃ p, HU m p ∧ ExactBin m 2 p (SliceFiberRel S η) := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨p, hp⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun z => ∃ o y, Pair1 m o y z ∧ SliceFiberRel S η o y)
    (by dsimp [SliceFiberRel]; fo_fixed)
  refine ⟨p, ?_, hp⟩
  apply hu_exact_bin L.comp L.uc S.theory.1.1.ext1 hp
  intro o y ⟨c, x, hpox, hy, hη⟩
  have hc : HU m c := hu_member2 S.objects_hu (H.valid.law.typedFib c y hy)
  have hx : HU m x := presheaf_value_hu F.valid
    (η.property.law.typed c y x hη).2
  have ho : HU m o := hu_pair L.comp L.uc S.theory.1.1.ext1 hc hx hpox
  exact ⟨ho, presheaf_value_hu H.valid hy⟩

/-- HU grade-two code for the restricted action along element arrows. -/
theorem slice_fiber_action_label (S : HUSite m)
    {F H : HUPresheaf S} (η : H ⟶ F) :
    ∃ q, HU m q ∧ ExactTer m 2 q (SliceFiberActionRel S η) := by
  have L := S.theory.1.1.levels 2 le_rfl
  obtain ⟨q, hq⟩ := fixed_comprehend (S.theory.2.1 2 le_rfl)
    (P := fun t => ∃ a y y', Triple1 m a y y' t ∧
      SliceFiberActionRel S η a y y')
    (by dsimp [SliceFiberActionRel]; fo_fixed)
  refine ⟨q, ?_, hq⟩
  apply hu_exact_ter L.comp L.uc S.theory.1.1.ext1 hq
  intro a y y' ⟨u, x, c, hpa, ht, hη, hact⟩
  obtain ⟨d, e, hu, hy, hy'⟩ := H.valid.law.typedAct u y y' hact
  have hua : HU m u :=
    hu_member2 S.arrows_hu (graph_endpoints S.laws.2.1 ht).1
  have hx : HU m x := presheaf_value_hu F.valid
    (η.property.law.typed c y x hη).2
  have ha : HU m a := hu_pair L.comp L.uc S.theory.1.1.ext1 hua hx hpa
  exact ⟨ha, presheaf_value_hu H.valid hy,
    presheaf_value_hu H.valid hy'⟩

end MLEST.HUInfinity.ChangeOfSite
