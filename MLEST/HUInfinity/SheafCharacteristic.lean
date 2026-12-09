import MLEST.HUInfinity.SheafOmega
import MLEST.HUInfinity.SheafPointwise

/-!
# Represented characteristic maps of HU sheaf monomorphisms

The characteristic sieve records where a section has a preimage under
the supplied actual graph. Its closure follows by constructing the unique
local lifts as one represented matching family and gluing them in the
domain sheaf.
-/

namespace MLEST.HUInfinity.Sheafification

open MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.Feferman MLEST.MRPPT CategoryTheory

variable {A : Type} {m : Membership A} {S : HUSite m}

def CharacteristicMember {F G : HUPresheaf S} (f : F ⟶ G)
    (c y u : A) : Prop :=
  ∃ d x z, Hom m S.cat d c u ∧ Ter m 2 f.val d x z ∧
    (G.code.read m).act u y z

def CharacteristicSieve {F G : HUPresheaf S} (f : F ⟶ G)
    (c y s : A) : Prop :=
  ∀ u, m 1 u s ↔ CharacteristicMember f c y u

theorem characteristic_sieve {F G : HUPresheaf S} (f : F ⟶ G)
    {c y s : A} (hs : CharacteristicSieve f c y s) : SieveOn m S.cat c s := by
  constructor
  · intro u hus
    obtain ⟨d, x, z, hu, _hn, _hg⟩ := (hs u).mp hus
    exact ⟨(graph_endpoints S.laws.1 hu.1).1, d, hu⟩
  · intro d e u v w hu hv hw hus
    obtain ⟨d', x, z, hu', hn, hg⟩ := (hs u).mp hus
    have hd : d' = d := (hom_ends S.laws hu' hu).1
    subst d'
    obtain ⟨x', hxx, _⟩ := F.valid.law.total e d v x hv
      (f.property.law.typed d x z hn).1
    obtain ⟨z', hzz, _⟩ := G.valid.law.total e d v z hv
      (f.property.law.typed d x z hn).2
    exact (hs w).mpr ⟨e, x', z', co_hom S.laws hv hu hw,
      f.property.law.natural e d v x x' z z' hv hxx hn hzz,
      G.valid.law.comp u v w y z z' hw hg hzz⟩

theorem characteristic_exists {F G : HUPresheaf S} (f : F ⟶ G)
    (c y : A) : ∃ s, HU m s ∧ CharacteristicSieve f c y s := by
  apply first_represent_arrow_subset S.theory S.arrows_hu
    (P := CharacteristicMember f c y) (by fo_fixed)
  rintro u ⟨d, x, z, hu, _hn, _hg⟩
  exact (graph_endpoints S.laws.1 hu.1).1

theorem characteristic_unique {F G : HUPresheaf S} {f : F ⟶ G}
    {c y s t : A} (hs : CharacteristicSieve f c y s)
    (ht : CharacteristicSieve f c y t) : s = t :=
  S.theory.1.1.ext1 s t (fun u => (hs u).trans (ht u).symm)

theorem characteristic_pullback {F G : HUPresheaf S} (f : F ⟶ G)
    {c d u y z s t : A} (hu : Hom m S.cat d c u)
    (hyz : (G.code.read m).act u y z)
    (hs : CharacteristicSieve f c y s) (ht : CharacteristicSieve f d z t) :
    PullbackSieve m S.cat u s t := by
  intro v
  constructor
  · intro hvt
    obtain ⟨e, x, a, hv, hn, hza⟩ := (ht v).mp hvt
    obtain ⟨w, hw, hwh⟩ := co_exists S.laws hv hu
    exact ⟨e, d, c, w, hv, hu, hw, (hs w).mpr
      ⟨e, x, a, hwh, hn, G.valid.law.comp u v w y z a hw hyz hza⟩⟩
  · rintro ⟨e, d', c', w, hv, hu', hw, hws⟩
    obtain ⟨hd, hc⟩ := hom_ends S.laws hu' hu
    subst d'
    subst c'
    obtain ⟨e', x, a, hw', hn, hya⟩ := (hs w).mp hws
    have he : e' = e := (hom_ends S.laws hw' (co_hom S.laws hv hu hw)).1
    subst e'
    obtain ⟨a', hza', _⟩ := G.valid.law.total e d v z hv
      (act_output S.laws G.valid.law hu hyz).2
    have hya' := G.valid.law.comp u v w y z a' hw hyz hza'
    have eq : a' = a := act_unique G.valid.law hya' hya
    exact (ht v).mpr ⟨e, x, a, hv, hn, eq ▸ hza'⟩

theorem characteristic_maximal_iff {F G : HUPresheaf S} (f : F ⟶ G)
    {c y s : A} (hy : (G.code.read m).fib c y)
    (hs : CharacteristicSieve f c y s) :
    MaximalSieve m S.cat c s ↔ ∃ x, Ter m 2 f.val c x y := by
  constructor
  · intro hmax
    obtain ⟨i, hi, hih⟩ := ident_exists S.laws (G.valid.law.typedFib c y hy)
    have his : m 1 i s := (hmax i).mpr
      ⟨(graph_endpoints S.laws.1 hih.1).1, hih.2⟩
    obtain ⟨d, x, z, hid, hn, hyz⟩ := (hs i).mp his
    have hd : d = c := (hom_ends S.laws hid hih).1
    subst d
    have eq : z = y := act_unique G.valid.law hyz (G.valid.law.ident c i y hi hy)
    exact ⟨x, eq ▸ hn⟩
  · rintro ⟨x, hxy⟩
    intro u
    constructor
    · intro hus
      obtain ⟨ha, d, hu⟩ := (characteristic_sieve f hs).typed u hus
      exact ⟨ha, hu.2⟩
    · rintro ⟨ha, hut⟩
      obtain ⟨d, hd, _⟩ := S.laws.1.2 u ha
      have hu : Hom m S.cat d c u := ⟨hd.2, hut⟩
      obtain ⟨x', hxx', _⟩ := F.valid.law.total d c u x hu
        (f.property.law.typed c x y hxy).1
      obtain ⟨y', hyy', _⟩ := G.valid.law.total d c u y hu hy
      exact (hs u).mpr ⟨d, x', y', hu,
        f.property.law.natural d c u x x' y y' hu hxx' hxy hyy', hyy'⟩

theorem sheaf_mono_graph_injective {F G : HUSheaf S} (f : F ⟶ G) [Mono f]
    {c x y z : A} (hx : Ter m 2 f.hom.val c x z)
    (hy : Ter m 2 f.hom.val c y z) : x = y := by
  have hxt := f.hom.property.law.typed c x z hx
  have hyt := f.hom.property.law.typed c y z hy
  have he := sheaf_mono_fiber_injective f c
    (((homApp_eq_iff f.hom c ⟨x, hxt.1⟩ ⟨z, hxt.2⟩).mpr hx).trans
      ((homApp_eq_iff f.hom c ⟨y, hyt.1⟩ ⟨z, hyt.2⟩).mpr hy).symm)
  exact congrArg Subtype.val he

/-- Exact graph of the unique local inverse images of a restricted section. -/
def LocalLiftRead {F G : HUPresheaf S} (f : F ⟶ G)
    (d cover z v x : A) : Prop :=
  m 1 v cover ∧ ∃ e a, Hom m S.cat e d v ∧
    (G.code.read m).act v z a ∧ Ter m 2 f.val e x a

theorem local_lift_matching {F G : HUSheaf S} (f : F ⟶ G) [Mono f]
    {c d u y z s t : A} (hu : Hom m S.cat d c u)
    (hyz : (G.obj.code.read m).act u y z)
    (hs : CharacteristicSieve f.hom c y s)
    (ht : PullbackSieve m S.cat u s t) :
    ∃ n, HU m n ∧ Matching m S.cat F.obj.code d t n ∧
      ∀ v x, FirstGraph2 m n v x ↔ LocalLiftRead f.hom d t z v x := by
  have hts := pullback_is_sieve S.laws hu (characteristic_sieve f.hom hs) ht
  have hdef : FixedDefAt m 2
      (fun p => ∃ v x, Pair1 m v x p ∧ LocalLiftRead f.hom d t z v x) := by
    fo_fixed
  have hcoords : ∀ v x, LocalLiftRead f.hom d t z v x → HU m v ∧ HU m x := by
    rintro v x ⟨hvt, e, a, _hv, _hza, hxa⟩
    exact ⟨hu_member2 S.arrows_hu (hts.typed v hvt).1,
      presheaf_value_hu F.obj.valid (f.hom.property.law.typed e x a hxa).1⟩
  obtain ⟨n, hnu, hn, read⟩ := first_binary_code_exists S.theory hdef hcoords
  refine ⟨n, hnu, ?_, read⟩
  constructor
  · exact hts
  · intro p hp
    obtain ⟨v, x, hpair, hvt, e, a, hv, _hza, hxa⟩ := (hn p).mp hp
    exact ⟨v, x, hpair, hvt, e, hv, (f.hom.property.law.typed e x a hxa).1⟩
  · intro v hvt
    obtain ⟨e, w, hv, hw, hws⟩ := (pullback_mem_iff S.laws hu ht v).mp hvt
    obtain ⟨e', x, a, hw', hxa, hya⟩ := (hs w).mp hws
    have he : e' = e := (hom_ends S.laws hw' (co_hom S.laws hv hu hw)).1
    subst e'
    obtain ⟨a', hza', _⟩ := G.obj.valid.law.total e d v z hv
      (act_output S.laws G.obj.valid.law hu hyz).2
    have heq : a' = a := act_unique G.obj.valid.law
      (G.obj.valid.law.comp u v w y z a' hw hyz hza') hya
    have hza : (G.obj.code.read m).act v z a := heq ▸ hza'
    refine ⟨x, (read v x).mpr ⟨hvt, e, a, hv, hza, hxa⟩, ?_⟩
    intro x' hx'
    obtain ⟨_hvt, e', a'', hv', hza'', hxa''⟩ := (read v x').mp hx'
    have he : e' = e := (hom_ends S.laws hv' hv).1
    subst e'
    have ha : a'' = a := act_unique G.obj.valid.law hza'' hza
    subst a''
    exact sheaf_mono_graph_injective f hxa'' hxa
  · intro e b v w k x x' hv hw hvw hvt hx hxx'
    obtain ⟨_hvt, e', a, hv', hza, hxa⟩ := (read v x).mp hx
    have he : e' = e := (hom_ends S.laws hv' hv).1
    subst e'
    obtain ⟨a', haa', _⟩ := G.obj.valid.law.total b e w a hw
      (f.hom.property.law.typed e x a hxa).2
    exact (read k x').mpr ⟨hts.downward e b v w k hv hw hvw hvt,
      b, a', co_hom S.laws hw hv hvw,
      G.obj.valid.law.comp v w k z a a' hvw hza haa',
      f.hom.property.law.natural b e w x x' a a' hw hxx' hxa haa'⟩

theorem characteristic_closed {F G : HUSheaf S} (f : F ⟶ G) [Mono f]
    {c y s : A} (hy : (G.obj.code.read m).fib c y)
    (hs : CharacteristicSieve f.hom c y s) : ClosedSieve S c s := by
  refine ⟨sieveCondition_iff.mpr (characteristic_sieve f.hom hs), ?_⟩
  intro d u t hu ht htcover
  obtain ⟨z, hyz, _⟩ := G.obj.valid.law.total d c u y hu hy
  obtain ⟨n, _hnu, hn, read⟩ := local_lift_matching f hu hyz hs ht
  obtain ⟨x, hx, _⟩ := F.property d t n htcover hn
  obtain ⟨a, hxa, _⟩ := f.hom.property.law.total d x hx.1
  have haz : a = z := by
    apply separated_local_equality S.theory S.laws S.arrows_hu S.topology_laws
      G.obj.valid (sheaf_isSeparated G.property) htcover
      (f.hom.property.law.typed d x a hxa).2
      (act_output S.laws G.obj.valid.law hu hyz).2
    intro v b hvt
    obtain ⟨x', hnx', _⟩ := hn.total v hvt
    obtain ⟨_hvt, e, b', hv, hzb', hx'b'⟩ := (read v x').mp hnx'
    have hxx' := hx.2 v x' hvt hnx'
    obtain ⟨b'', hab'', _⟩ := G.obj.valid.law.total e d v a hv
      (f.hom.property.law.typed d x a hxa).2
    have hx'b'' := f.hom.property.law.natural e d v x x' a b'' hv hxx' hxa hab''
    have heq : b'' = b' := nat_unique f.hom.property.law hx'b'' hx'b'
    have hab' : (G.obj.code.read m).act v a b' := heq ▸ hab''
    constructor
    · intro hab
      have hb : b = b' := act_unique G.obj.valid.law hab hab'
      exact hb.symm ▸ hzb'
    · intro hzb
      have hb : b = b' := act_unique G.obj.valid.law hzb hzb'
      exact hb.symm ▸ hab'
  exact (hs u).mpr ⟨d, x, z, hu, haz ▸ hxa, hyz⟩

def CharacteristicRelation {F G : HUPresheaf S} (f : F ⟶ G)
    (c y s : A) : Prop :=
  (G.code.read m).fib c y ∧ CharacteristicSieve f c y s

theorem characteristic_law {F G : HUSheaf S} (f : F ⟶ G) [Mono f] :
    NatLaw m S.cat (G.obj.code.read m) ((omegaPresheaf S).code.read m)
      (CharacteristicRelation f.hom) := by
  constructor
  · intro c y s hs
    refine ⟨hs.1, ?_⟩
    rw [omega_read]
    exact ⟨G.obj.valid.law.typedFib c y hs.1, characteristic_closed f hs.1 hs.2⟩
  · intro c y hy
    obtain ⟨s, _hsu, hs⟩ := characteristic_exists f.hom c y
    exact ⟨s, ⟨hy, hs⟩, fun t ht => characteristic_unique ht.2 hs⟩
  · intro d c u y z s t hu hyz hs hst
    obtain ⟨r, _hru, hr⟩ := characteristic_exists f.hom d z
    have hpr := characteristic_pullback f.hom hu hyz hs.2 hr
    have hpt := (omega_act_pullback (omega_read S) hu hst).2
    have he : r = t := pullback_unique S.theory.1.1.ext1 hpr hpt
    exact ⟨(act_output S.laws G.obj.valid.law hu hyz).2, he ▸ hr⟩

theorem characteristic_rep {F G : HUSheaf S} (f : F ⟶ G) :
    NRep m 2 (CharacteristicRelation f.hom) := by
  apply fixed_comprehend (S.theory.2.1 2 le_rfl)
  fo_fixed

/-- The actual represented characteristic map into the closed-sieve sheaf. -/
noncomputable def characteristicMap {F G : HUSheaf S} (f : F ⟶ G) [Mono f] :
    G ⟶ omegaSheaf S :=
  ObjectProperty.homMk
    (huHomOfRelation (CharacteristicRelation f.hom) (characteristic_law f) (characteristic_rep f))

theorem characteristicMap_read {F G : HUSheaf S} (f : F ⟶ G) [Mono f]
    (c y s : A) :
    Ter m 2 (characteristicMap f).hom.val c y s ↔
      (G.obj.code.read m).fib c y ∧ CharacteristicSieve f.hom c y s :=
  huHomOfRelation_read (CharacteristicRelation f.hom) (characteristic_law f)
    (characteristic_rep f) c y s

end MLEST.HUInfinity.Sheafification
