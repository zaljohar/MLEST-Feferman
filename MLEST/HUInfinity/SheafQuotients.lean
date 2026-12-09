import MLEST.HUInfinity.Operations

/-!
# Represented HU subsets and effective quotients

Verification status is recorded in `HU_SHEAFIFICATION_STATUS.md`.

The constructions use the existing fixed-container comprehension at membership
two. An equivalence class is read through membership one when its label is a
variable. The equivalence relation itself is a fixed represented graph. Thus
the class object, projection, and factor maps are all actual grade-two labels;
there is no comprehension over arbitrary external predicates and no use of
Replacement or of an external quotient carrier.

These lemmas supply the quotient step needed for matching-family constructions.
They do not by themselves assert a sheafification theorem.
-/

namespace MLEST.HUInfinity.SheafQuotients

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

/-- A definable subclass of a fixed HU object is represented by an HU label.
The explicit `FixedDefAt` premise is the permitted syntax, not an arbitrary
predicate-comprehension assumption. -/
theorem hu_fixed_subset (U : UnlimitedTheory m) {a : A} (ha : HU m a)
    {P : A → Prop} (hP : FixedDefAt m 2 P)
    (bounded : ∀ x, P x → m 2 x a) :
    ∃ b, HU m b ∧ Rep m 2 b P := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨b, hb⟩ := fixed_comprehend (U.2.1 2 le_rfl) hP
  exact ⟨b, hu_subset L.comp L.uc ha (fun x hx => bounded x ((hb x).mp hx)), hb⟩

/-- The graph readout of the fixed label `r` is an equivalence relation
on the second extension of `a`. -/
structure EquivalenceOn (m : Membership A) (a r : A) : Prop where
  typed : ∀ x y, Graph2 m r x y → m 2 x a ∧ m 2 y a
  refl : ∀ x, m 2 x a → Graph2 m r x x
  symm : ∀ x y, Graph2 m r x y → Graph2 m r y x
  trans : ∀ x y z, Graph2 m r x y → Graph2 m r y z → Graph2 m r x z

/-- First-membership readout of a class. The varying container `c` occurs
only at membership one, so this predicate can be used in FCC at grade two. -/
def ClassOn (m : Membership A) (a r x c : A) : Prop :=
  Rep m 1 c (fun y => m 2 y a ∧ Graph2 m r x y)

theorem class_hu (U : UnlimitedTheory m) {a r x c : A}
    (ha : HU m a) (hc : ClassOn m a r x c) : HU m c := by
  have L := U.1.1.levels 2 le_rfl
  apply hu_first_collection L.comp L.uc U.1.1.ext1
  intro y hy
  exact hu_member2 ha ((hc y).mp hy).1

theorem class_subset (U : UnlimitedTheory m) {a r x c : A}
    (ha : HU m a) (hc : ClassOn m a r x c) : Sub m 2 c a := by
  have hu := class_hu U ha hc
  intro y hy
  exact ((hc y).mp ((hu_uniform hu y).mpr hy)).1

theorem class_exists (U : UnlimitedTheory m) {a : A} (ha : HU m a)
    (r x : A) : ∃ c, HU m c ∧ ClassOn m a r x c := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨c, hc⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun y => m 2 y a ∧ Graph2 m r x y) (by fo_fixed)
  have hu : HU m c := hu_subset L.comp L.uc ha (fun y hy => ((hc y).mp hy).1)
  exact ⟨c, hu, fun y => (hu_uniform hu y).trans (hc y)⟩

theorem class_unique (ext1 : Ext m 1) {a r x c d : A}
    (hc : ClassOn m a r x c) (hd : ClassOn m a r x d) : c = d :=
  ext1 c d (fun y => (hc y).trans (hd y).symm)

theorem class_transfer {a r x y c : A} (E : EquivalenceOn m a r)
    (hxy : Graph2 m r x y) (hc : ClassOn m a r x c) :
    ClassOn m a r y c := by
  intro z
  refine (hc z).trans ?_
  constructor
  · intro hz
    exact ⟨hz.1, E.trans y x z (E.symm x y hxy) hz.2⟩
  · intro hz
    exact ⟨hz.1, E.trans x y z hxy hz.2⟩

theorem class_same {a r x y c : A} (E : EquivalenceOn m a r)
    (hy : m 2 y a) (hxclass : ClassOn m a r x c)
    (hyclass : ClassOn m a r y c) : Graph2 m r x y :=
  ((hxclass y).mp ((hyclass y).mpr ⟨hy, E.refl y hy⟩)).2

/-- Equality of the actual class labels is exactly equivalence of their
representatives. Both directions use the represented classes themselves. -/
theorem class_eq_iff_related (ext1 : Ext m 1) {a r x y c d : A}
    (E : EquivalenceOn m a r) (hy : m 2 y a)
    (hc : ClassOn m a r x c) (hd : ClassOn m a r y d) :
    c = d ↔ Graph2 m r x y := by
  constructor
  · intro eq
    subst d
    exact class_same E hy hc hd
  · intro hxy
    exact class_unique ext1 (class_transfer E hxy hc) hd

/-- A class can be read at membership two without changing its relation
section. This is the ordinary HU conversion, not a grade-raising step. -/
theorem class_second_mem_iff (U : UnlimitedTheory m) {a r x c : A}
    (ha : HU m a) (E : EquivalenceOn m a r)
    (hc : ClassOn m a r x c) (y : A) :
    m 2 y c ↔ Graph2 m r x y := by
  have hu := class_hu U ha hc
  refine ((hu_uniform hu y).symm.trans (hc y)).trans ?_
  exact ⟨And.right, fun h => ⟨(E.typed x y h).2, h⟩⟩

theorem class_contains_representative (U : UnlimitedTheory m) {a r x c : A}
    (ha : HU m a) (E : EquivalenceOn m a r) (hx : m 2 x a)
    (hc : ClassOn m a r x c) : m 2 x c :=
  (class_second_mem_iff U ha E hc x).mpr (E.refl x hx)

/-- Exact object and exact projection graph, both at membership two. -/
structure QuotientOn (m : Membership A) (a r q p : A) : Prop where
  classes : Rep m 2 q (fun c => ∃ x, m 2 x a ∧ ClassOn m a r x c)
  projection : MapOn m p a q
  projection_exact : ∀ x c, Graph2 m p x c ↔ m 2 x a ∧ ClassOn m a r x c

/-- Construct the class object and the projection using FCC at grade two.
Even before imposing equivalence laws this constructs the exact image of
the map sending an element to its represented relation section. -/
theorem hu_quotient (U : UnlimitedTheory m) {a : A} (ha : HU m a) (r : A) :
    ∃ q p, HU m q ∧ HU m p ∧ QuotientOn m a r q p := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  have ext1 := U.1.1.ext1
  have HQ : ∃ q, Rep m 2 q (fun c => ∃ x, m 2 x a ∧ ClassOn m a r x c) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨q, hq⟩ := HQ
  have hqu : HU m q := hu_collection L.comp L.uc (by
    intro c hc
    obtain ⟨x, _hx, hclass⟩ := (hq c).mp hc
    exact class_hu U ha hclass)
  have HP : ∃ p, RelCode m p (fun x c => m 2 x a ∧ ClassOn m a r x c) := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    fo_fixed
  obtain ⟨p, hp⟩ := HP
  have ends : ∀ x c, (m 2 x a ∧ ClassOn m a r x c) → m 2 x a ∧ m 2 c q := by
    intro x c hc
    exact ⟨hc.1, (hq c).mpr ⟨x, hc⟩⟩
  have total : ∀ x, m 2 x a → ∃! c, m 2 x a ∧ ClassOn m a r x c := by
    intro x hx
    obtain ⟨c, _hcu, hc⟩ := class_exists U ha r x
    exact ⟨c, ⟨hx, hc⟩, fun d hd => class_unique ext1 hd.2 hc⟩
  have pm : MapOn m p a q := map_of_rel finite hp ends total
  exact ⟨q, p, hqu, hu_map L.comp L.uc ext1 ha hqu pm,
    ⟨hq, pm, rel_read finite hp⟩⟩

theorem quotient_surjective {a r q p : A} (Q : QuotientOn m a r q p)
    (c : A) (hc : m 2 c q) : ∃ x, Graph2 m p x c := by
  obtain ⟨x, hx, hclass⟩ := (Q.classes c).mp hc
  exact ⟨x, (Q.projection_exact x c).mpr ⟨hx, hclass⟩⟩

theorem quotient_kernel {a r q p : A} (E : EquivalenceOn m a r)
    (Q : QuotientOn m a r q p) (x y : A) :
    Graph2 m r x y ↔ ∃ c, Graph2 m p x c ∧ Graph2 m p y c := by
  constructor
  · intro hxy
    have ends := E.typed x y hxy
    obtain ⟨c, hc, _⟩ := Q.projection.2 x ends.1
    have hclass := ((Q.projection_exact x c).mp hc.2).2
    exact ⟨c, hc.2,
      (Q.projection_exact y c).mpr ⟨ends.2, class_transfer E hxy hclass⟩⟩
  · rintro ⟨c, hx, hy⟩
    have hxc := (Q.projection_exact x c).mp hx
    have hyc := (Q.projection_exact y c).mp hy
    exact class_same E hyc.1 hxc.2 hyc.2

/-- Effectiveness stated for two already supplied projection values. -/
theorem projection_eq_iff_related (ext1 : Ext m 1) {a r q p x y c d : A}
    (E : EquivalenceOn m a r) (Q : QuotientOn m a r q p)
    (hxc : Graph2 m p x c) (hyd : Graph2 m p y d) :
    c = d ↔ Graph2 m r x y := by
  have hc := (Q.projection_exact x c).mp hxc
  have hd := (Q.projection_exact y d).mp hyd
  exact class_eq_iff_related ext1 E hd.1 hc.2 hd.2

/-- The exact quotient object is a represented subset of the ordinary HU
powerset. No new quotient universe or change of membership grade is needed. -/
theorem quotient_sub_power (U : UnlimitedTheory m) {a r q p power : A}
    (ha : HU m a) (Q : QuotientOn m a r q p) (H : PowerOn m power a) :
    Sub m 2 q power := by
  intro c hc
  obtain ⟨x, _hx, hclass⟩ := (Q.classes c).mp hc
  exact (H c).mpr (class_subset U ha hclass)

/-- A represented map is constant on the encoded equivalence classes. -/
def InvariantOn (m : Membership A) (r f : A) : Prop :=
  ∀ x y z, Graph2 m r x y → Graph2 m f x z → Graph2 m f y z

/-- Exact represented factorization through the quotient. The factor graph
is formed by the fixed formula `∃ x, p(x,c) ∧ f(x,z)`, and uniqueness is
equality of the actual graph labels. -/
theorem hu_quotient_factor (U : UnlimitedTheory m)
    {a r q p b f : A} (hq : HU m q) (hb : HU m b)
    (E : EquivalenceOn m a r) (Q : QuotientOn m a r q p)
    (F : MapOn m f a b) (invariant : InvariantOn m r f) :
    ∃! h, HU m h ∧ MapOn m h q b ∧ PointwiseComposite m p h f := by
  have L := U.1.1.levels 2 le_rfl
  have finite := U.1.2.1
  have ext1 := U.1.1.ext1
  let R : A → A → Prop := fun c z => ∃ x, Graph2 m p x c ∧ Graph2 m f x z
  have HR : ∃ h, RelCode m h R := by
    apply fixed_comprehend (U.2.1 2 le_rfl)
    dsimp [R]
    fo_fixed
  obtain ⟨h, hh⟩ := HR
  have ends : ∀ c z, R c z → m 2 c q ∧ m 2 z b := by
    rintro c z ⟨x, hxc, hxz⟩
    exact ⟨(graph_endpoints Q.projection hxc).2, (graph_endpoints F hxz).2⟩
  have total : ∀ c, m 2 c q → ∃! z, R c z := by
    intro c hc
    obtain ⟨x, hxc⟩ := quotient_surjective Q c hc
    obtain ⟨z, hz, _⟩ := F.2 x (graph_endpoints Q.projection hxc).1
    refine ⟨z, ⟨x, hxc, hz.2⟩, ?_⟩
    rintro z' ⟨x', hx'c, hx'z'⟩
    have hxx' : Graph2 m r x x' := (quotient_kernel E Q x x').mpr ⟨c, hxc, hx'c⟩
    exact graph_functional F hx'z' (invariant x x' z hxx' hz.2)
  have H : MapOn m h q b := map_of_rel finite hh ends total
  have equation : PointwiseComposite m p h f := by
    intro x z
    constructor
    · intro hxz
      obtain ⟨c, hc, _⟩ := Q.projection.2 x (graph_endpoints F hxz).1
      exact ⟨c, hc.2, (rel_read finite hh c z).mpr ⟨x, hc.2, hxz⟩⟩
    · rintro ⟨c, hxc, hcz⟩
      obtain ⟨x', hx'c, hx'z⟩ := (rel_read finite hh c z).mp hcz
      exact invariant x' x z ((quotient_kernel E Q x' x).mpr ⟨c, hx'c, hxc⟩) hx'z
  refine ⟨h, ⟨hu_map L.comp L.uc ext1 hq hb H, H, equation⟩, ?_⟩
  intro h' H'
  apply graph_ext ext1 L.ext H'.2.1 H
  intro c z
  constructor
  · intro hcz
    obtain ⟨x, hxc⟩ := quotient_surjective Q c (graph_endpoints H'.2.1 hcz).1
    have hxz : Graph2 m f x z := (H'.2.2 x z).mpr ⟨c, hxc, hcz⟩
    exact (rel_read finite hh c z).mpr ⟨x, hxc, hxz⟩
  · intro hcz
    obtain ⟨x, hxc, hxz⟩ := (rel_read finite hh c z).mp hcz
    obtain ⟨c', hxc', hc'z⟩ := (H'.2.2 x z).mp hxz
    have eq : c' = c := graph_functional Q.projection hxc' hxc
    subst c'
    exact hc'z

/-- Combined ordinary HU effective-quotient theorem, at grade two throughout.
Every invariant represented map into an HU object has exactly one represented
HU factor through the constructed projection. -/
theorem hu_effective_quotient (U : UnlimitedTheory m) {a r : A}
    (ha : HU m a) (E : EquivalenceOn m a r) :
    ∃ q p, HU m q ∧ HU m p ∧ QuotientOn m a r q p ∧
      (∀ c, m 2 c q → ∃ x, Graph2 m p x c) ∧
      (∀ x y, Graph2 m r x y ↔ ∃ c, Graph2 m p x c ∧ Graph2 m p y c) ∧
      ∀ b f, HU m b → MapOn m f a b → InvariantOn m r f →
        ∃! h, HU m h ∧ MapOn m h q b ∧ PointwiseComposite m p h f := by
  obtain ⟨q, p, hq, hp, Q⟩ := hu_quotient U ha r
  exact ⟨q, p, hq, hp, Q, quotient_surjective Q, quotient_kernel E Q,
    fun _ _ hb F invariant => hu_quotient_factor U hq hb E Q F invariant⟩

end MLEST.HUInfinity.SheafQuotients
