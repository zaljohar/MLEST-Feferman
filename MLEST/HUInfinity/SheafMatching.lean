import MLEST.HUInfinity.SheafificationSpecification
import MLEST.HUInfinity.SheafQuotients

/-!
# Bounded objects of represented matching families

This file constructs the total value bound and the object of all represented
covering matching families. In particular, pointwise HU fibers do not have to
be collected by Replacement: their already represented total-fiber graph
provides a single bound. Varying sieves and matching graphs are read at grade
one; the fixed site, topology and presheaf codes are read at grade two.

The explicit condition predicates below expand the Prop structures into the
finite first-order fragment accepted by `fo_fixed`. No arbitrary external
predicate comprehension is used.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT

variable {A : Type} {m : Membership A}

theorem hu_pair_coordinates {x y p : A} (hp : HU m p)
    (hpair : Pair1 m x y p) : HU m x ∧ HU m y := by
  obtain ⟨s, t, _hs, ht, hst⟩ := hpair
  have htu : HU m t := hu_member1 hp ((hst t).mpr (Or.inr rfl))
  exact ⟨hu_member1 htu ((ht x).mpr (Or.inl rfl)),
    hu_member1 htu ((ht y).mpr (Or.inr rfl))⟩

theorem presheaf_value_hu {C : CatFields A} {F : PresheafCode A}
    (HF : PresheafOn m C F) {c x : A} (hx : (F.read m).fib c x) :
    HU m x := by
  obtain ⟨p, hp, hm⟩ := hx
  exact (hu_pair_coordinates (hu_member2 HF.fibers_hu hm) hp).2

/-- Untagged values are collected from a fixed represented fiber graph. -/
def TotalValues (m : Membership A) (F : PresheafCode A) (v : A) : Prop :=
  Rep m 2 v (fun x => ∃ c, (F.read m).fib c x)

theorem hu_total_values (U : UnlimitedTheory m) {C : CatFields A}
    {F : PresheafCode A} (HF : PresheafOn m C F) :
    ∃ v, HU m v ∧ TotalValues m F v := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨v, hv⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun x => ∃ c, (F.read m).fib c x) (by fo_fixed)
  refine ⟨v, hu_collection L.comp L.uc ?_, hv⟩
  intro x hx
  obtain ⟨c, hc⟩ := (hv x).mp hx
  exact presheaf_value_hu HF hc

/-- Every represented total HU presheaf has the pointwise HU-fiber interface.
Each fiber is cut out by a fixed graph formula, without choosing all fibers
as an additional family. -/
theorem presheaf_hu_fibers (U : UnlimitedTheory m) {C : CatFields A}
    {F : PresheafCode A} (HF : PresheafOn m C F) :
    HUFibers m C (F.read m) := by
  have L := U.1.1.levels 2 le_rfl
  intro c _hc
  obtain ⟨b, hb⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun x => (F.read m).fib c x) (by fo_fixed)
  exact ⟨b, hu_collection L.comp L.uc (fun x hx =>
    presheaf_value_hu HF ((hb x).mp hx)), fun x => (hb x).symm⟩

/-- Import the existing grade-two relational presheaf interface into the
concrete sheafification interface. The total code is supplied by PRep;
there is no assumption choosing representatives of all fibers together. -/
theorem presheaf_code_of_grade_two (U : UnlimitedTheory m)
    {C : CatFields A} {F : PData A} (LC : CatLaws m C)
    (hC0 : HU m C.objects) (hC1 : HU m C.arrows)
    (HF : PshLaw m C F) (hF : HUFibers m C F) (hrep : PRep m 2 F) :
    ∃ K : PresheafCode A, PresheafOn m C K ∧ K.read m = F := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨p, q, hpU, hqU, hp, hq⟩ :=
    hu_presheaf_codes L.comp L.uc U.1.1.ext1 LC hC0 hC1 HF hF hrep
  let K : PresheafCode A := ⟨p, q⟩
  have hread : K.read m = F := readP_eq U.1.2.1 hp hq
  refine ⟨K, ⟨hpU, hqU, ?_, ?_, ?_⟩, hread⟩
  · change ExactBin m 2 p (K.read m).fib
    rw [hread]
    exact hp
  · change ExactTer m 2 q (K.read m).act
    rw [hread]
    exact hq
  · rw [hread]
    exact HF

/-- Grade-two represented natural maps also enter the concrete interface
with their original exact graph label and its derived HU proof. -/
theorem natural_code_of_grade_two (U : UnlimitedTheory m)
    {C : CatFields A} {F G : PresheafCode A} {t : NRel A}
    (hC0 : HU m C.objects) (HF : PresheafOn m C F) (HG : PresheafOn m C G)
    (ht : NatLaw m C (F.read m) (G.read m) t) (hrep : NRep m 2 t) :
    ∃ n, NaturalCode m C F G n ∧ ∀ c x y, Ter m 2 n c x y ↔ t c x y := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨n, hnU, hn⟩ := hu_natural_transformation_exists L.comp L.uc
    U.1.1.ext1 hC0 HF.law HG.law (presheaf_hu_fibers U HF)
    (presheaf_hu_fibers U HG) ht hrep
  have he : Ter m 2 n = t := by
    funext c x y
    exact propext (ter_read U.1.2.1 hn c x y)
  refine ⟨n, ⟨hnU, ?_, ?_⟩, ter_read U.1.2.1 hn⟩
  · rw [he]
    exact hn
  · rw [he]
    exact ht

theorem matching_hu_of_code (U : UnlimitedTheory m) {C : CatFields A}
    {F : PresheafCode A} {c s q : A} (hC1 : HU m C.arrows)
    (HF : PresheafOn m C F) (hq : Matching m C F c s q) : HU m q := by
  have L := U.1.1.levels 2 le_rfl
  exact matching_hu L.comp L.uc U.1.1.ext1 hC1 HF.law
    (presheaf_hu_fibers U HF) hq

/-- A matching graph is a represented subset of arrows times total values. -/
theorem matching_subset_product (U : UnlimitedTheory m) {C : CatFields A}
    {F : PresheafCode A} {c s q v p : A} (hC1 : HU m C.arrows)
    (HF : PresheafOn m C F) (hv : TotalValues m F v)
    (hp : ProductOn m p C.arrows v) (hq : Matching m C F c s q) :
    Sub m 2 q p := by
  have hqu := matching_hu_of_code U hC1 HF hq
  intro z hz
  obtain ⟨u, x, hpair, hu, d, _hd, hx⟩ :=
    hq.typed z ((hu_uniform hqu z).mpr hz)
  exact (hp z).mpr ⟨u, x, hpair, (hq.sieve.typed u hu).1,
    (hv x).mpr ⟨d, hx⟩⟩

/-- The finite first-order content of the sieve structure. -/
def SieveCondition (m : Membership A) (C : CatFields A) (c s : A) : Prop :=
  (∀ u, m 1 u s → m 2 u C.arrows ∧ ∃ d, Hom m C d c u) ∧
  (∀ d e u v w, Hom m C d c u → Hom m C e d v →
    Co m C u v w → m 1 u s → m 1 w s)

theorem sieveCondition_iff {C : CatFields A} {c s : A} :
    SieveCondition m C c s ↔ SieveOn m C c s := by
  constructor
  · intro h
    exact ⟨h.1, h.2⟩
  · intro h
    exact ⟨h.typed, h.downward⟩

/-- The finite first-order content of a represented matching family. -/
def MatchingCondition (m : Membership A) (C : CatFields A)
    (F : PresheafCode A) (c s q : A) : Prop :=
  SieveCondition m C c s ∧
  (∀ p, m 1 p q → ∃ u x, Pair1 m u x p ∧ m 1 u s ∧
    ∃ d, Hom m C d c u ∧ (F.read m).fib d x) ∧
  (∀ u, m 1 u s → ∃! x, FirstGraph2 m q u x) ∧
  (∀ d e u v w x y, Hom m C d c u → Hom m C e d v →
    Co m C u v w → m 1 u s → FirstGraph2 m q u x →
    (F.read m).act v x y → FirstGraph2 m q w y)

theorem matchingCondition_iff {C : CatFields A} {F : PresheafCode A}
    {c s q : A} : MatchingCondition m C F c s q ↔ Matching m C F c s q := by
  constructor
  · intro h
    exact ⟨sieveCondition_iff.mp h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  · intro h
    exact ⟨sieveCondition_iff.mpr h.sieve, h.typed, h.total, h.compatible⟩

/-- An exact object of all triples (base object, covering sieve, matching
graph). Its elements and its two graph coordinates are actual HU labels. -/
def MatchingObjectOn (m : Membership A) (C : CatFields A) (J : A)
    (F : PresheafCode A) (M : A) : Prop :=
  Rep m 2 M (fun z => ∃ c s q,
    Triple1 m c s q z ∧ Covers m J c s ∧ Matching m C F c s q)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem hu_matching_object (U : UnlimitedTheory m) {C : CatFields A}
    {J : A} {F : PresheafCode A} (hC0 : HU m C.objects)
    (hC1 : HU m C.arrows) (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) :
    ∃ M, HU m M ∧ MatchingObjectOn m C J F M := by
  have L := U.1.1.levels 2 le_rfl
  obtain ⟨M, hM⟩ := fixed_comprehend (U.2.1 2 le_rfl)
    (P := fun z => ∃ c s q,
      Triple1 m c s q z ∧ Covers m J c s ∧ MatchingCondition m C F c s q)
    (by fo_fixed)
  have exactM : MatchingObjectOn m C J F M := by
    intro z
    refine (hM z).trans ?_
    constructor
    · rintro ⟨c, s, q, ht, hc, hm⟩
      exact ⟨c, s, q, ht, hc, matchingCondition_iff.mp hm⟩
    · rintro ⟨c, s, q, ht, hc, hm⟩
      exact ⟨c, s, q, ht, hc, matchingCondition_iff.mpr hm⟩
  refine ⟨M, hu_collection L.comp L.uc ?_, exactM⟩
  intro z hz
  obtain ⟨c, s, q, ht, hc, hm⟩ := (exactM z).mp hz
  exact hu_triple L.comp L.uc U.1.1.ext1
    (hu_member2 hC0 (cover_typed hJ hc).1)
    (sieve_hu L.comp L.uc U.1.1.ext1 hC1 hm.sieve)
    (matching_hu_of_code U hC1 HF hm) ht

/-- The explicit finite-product/powerset bound for the entire matching
object. Triple1 is encoded as (c,(s,q)), hence two binary products. -/
theorem matching_object_bound (U : UnlimitedTheory m) {C : CatFields A}
    {J : A} {F : PresheafCode A} {M v pv ps pq pairB bound : A}
    (hC1 : HU m C.arrows) (hJ : TopologyOn m C J)
    (HF : PresheafOn m C F) (hM : MatchingObjectOn m C J F M)
    (hv : TotalValues m F v) (hpv : ProductOn m pv C.arrows v)
    (hps : PowerOn m ps C.arrows) (hpq : PowerOn m pq pv)
    (hpairB : ProductOn m pairB ps pq)
    (hbound : ProductOn m bound C.objects pairB) : Sub m 2 M bound := by
  have L := U.1.1.levels 2 le_rfl
  intro z hz
  obtain ⟨c, s, q, ht, hc, hm⟩ := (hM z).mp hz
  obtain ⟨sq, hsq, hcsq⟩ := ht
  have hsu := sieve_hu L.comp L.uc U.1.1.ext1 hC1 hm.sieve
  have hs : m 2 s ps := (hps s).mpr (fun u hu =>
    (hm.sieve.typed u ((hu_uniform hsu u).mpr hu)).1)
  have hq : m 2 q pq := (hpq q).mpr
    (matching_subset_product U hC1 HF hv hpv hm)
  exact (hbound z).mpr ⟨c, sq, hcsq, (cover_typed hJ hc).1,
    (hpairB sq).mpr ⟨s, q, hsq, hs, hq⟩⟩

end MLEST.HUInfinity.Sheafification
