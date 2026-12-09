import HUMeasurableHull
import HUStageInterpretation
import HUMeasurableRegular
import MLEST.HUInfinity.LargeAuxiliary
import Mathlib.SetTheory.Cardinal.Regular

noncomputable section
namespace MLEST.HUInfinity.LargeArrayData
open MLEST.Reference MLEST.HUInfinity.MeasurableCylinder MLEST.HUInfinity.MeasurableHull
open FirstOrder FirstOrder.Language Filter
open scoped Cardinal Filter

variable {A I : Type} [Nonempty A] [LinearOrder I] [CylinderInput I]
variable {m : Membership A} {κ δ : Cardinal.{0}}
variable (G : LargeArrayData I m κ δ)

local instance : L.Structure G.Node := structureOf G.auxiliaryMembership

abbrev FullAux := Hull (I := I) G.Node
abbrev auxMem := membershipOf G.FullAux

def upperPoint : G.FullAux := point G.indexNode 0
def groundLabel (a : A) : G.FullAux := groundEmbedding (G.labelNode a)
def InUpper (x : G.FullAux) : Prop := G.auxMem 5 G.upperPoint x

theorem ground_stage_eventually (i₀ : I) {a : A} (ha : a ∈ (G.stage i₀).hull) :
    ∀ᶠ i in (↑(CylinderInput.base : Ultrafilter I) : Filter I), a ∈ (G.stage i).hull :=
  (CylinderInput.tails i₀).mono (fun i hi => (G.link i₀ i hi).subset ha)

theorem ground_label_upper (i₀ : I) {a : A} (ha : a ∈ (G.stage i₀).hull) :
    G.InUpper (G.groundLabel a) := by
  let f : Fin 2 → Assign I → G.Node := ![fun v => G.indexNode (v 0), fun _ => G.labelNode a]
  have hf (i : Fin 2) : FiniteSupport (f i) := by
    fin_cases i
    · exact coordinate_support G.indexNode 0
    · exact constant_support (G.labelNode a)
  have he : (fun i => hullCast (f i) (hf i)) = ![G.upperPoint, G.groundLabel a] := by
    funext i
    fin_cases i <;> rfl
  have h := (hull_los (atomMem 5 (0 : Fin 2) 1) f hf).mpr
    (by
      apply (coordinate_eventually (CylinderInput.base : Ultrafilter I) 0
        (fun i => a ∈ (G.stage i).hull)).mpr (G.ground_stage_eventually i₀ ha) |>.mono
      intro v hv
      simpa [f, mem_realize, membership_structure, LargeArrayData.auxiliaryMembership,
        LargeArrayData.indexNode, LargeArrayData.labelNode] using hv)
  rw [he] at h
  simpa [InUpper, mem_realize] using h

omit [CylinderInput I] in
private theorem ground_fiber_description (a : A) :
    {y : G.Node | (atomMem 7 (1 : Fin 2) 0).Realize
      (Fin.snoc (fun _ : Fin 1 => G.labelNode a) y)} =
        G.labelNode '' {x : A | m 1 x a} := by
  ext y
  have h0 : (Fin.snoc (fun _ : Fin 1 => G.labelNode a) y : Fin 2 → G.Node) 0 = G.labelNode a := by
    simp [Fin.snoc]
  have h1 : (Fin.snoc (fun _ : Fin 1 => G.labelNode a) y : Fin 2 → G.Node) 1 = y := by
    simp [Fin.snoc]
  simp only [Set.mem_ofPred_eq, mem_realize, membership_structure, h0, h1]
  constructor
  · cases y with
    | inr l => simp [LargeArrayData.auxiliaryMembership, LargeArrayData.labelNode]
    | inl b =>
      cases b with
      | index i => simp [LargeArrayData.auxiliaryMembership, LargeArrayData.labelNode]
      | code c => simp [LargeArrayData.auxiliaryMembership, LargeArrayData.labelNode]
      | label x => exact fun h => ⟨x, h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- Small first-membership fibers of actual ground labels gain no members
in the entire auxiliary hull, and hence none in the upper stage. -/
theorem small_label_members_are_ground
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    (a : A) (small : #{x : A | m 1 x a} < δ) :
    ∀ y : G.FullAux, G.auxMem 7 y (G.groundLabel a) →
      ∃ x : A, m 1 x a ∧ G.groundLabel x = y := by
  intro y hy
  let p := atomMem 7 (1 : Fin 2) 0
  let v : Fin 1 → G.Node := fun _ => G.labelNode a
  have hcard : #{z : G.Node | p.Realize (Fin.snoc v z)} < δ := by
    change #{z : G.Node | (atomMem 7 (1 : Fin 2) 0).Realize
      (Fin.snoc (fun _ : Fin 1 => G.labelNode a) z)} < δ
    rw [G.ground_fiber_description a]
    exact Cardinal.mk_image_le.trans_lt small
  have hx : p.Realize (Fin.snoc (groundEmbedding ∘ v) y) := by
    have h0 : (Fin.snoc (groundEmbedding ∘ v) y : Fin 2 → G.FullAux) 0 = G.groundLabel a := by
      simp [Fin.snoc, v, groundLabel]
    have h1 : (Fin.snoc (groundEmbedding ∘ v) y : Fin 2 → G.FullAux) 1 = y := by simp [Fin.snoc]
    simpa [p, mem_realize, h0, h1] using hy
  obtain ⟨z, hz, he⟩ := small_ground_fiber_exact complete p v hcard y hx
  change z ∈ {z : G.Node | (atomMem 7 (1 : Fin 2) 0).Realize
    (Fin.snoc (fun _ : Fin 1 => G.labelNode a) z)} at hz
  rw [G.ground_fiber_description a] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx, he⟩

/-- Every large ground extension of an actual stage label has a member
in the upper stage that moves under the shift. -/
theorem large_label_has_moved_upper_member (i₀ : I) {a : A}
    (ha : a ∈ (G.stage i₀).hull) (large : δ ≤ #{x : A | m 1 x a}) :
    ∃ y : G.FullAux, G.InUpper y ∧ G.auxMem 7 y (G.groundLabel a) ∧ translate (-1) y ≠ y := by
  let S := {x : G.Stage i₀ // m 1 x.val a}
  have size : #I ≤ #S := G.index_card.le.trans ((G.stage i₀).largeMembers a ha large)
  obtain ⟨e⟩ := (Cardinal.le_def I S).mp size
  let q (i : I) := G.labelNode (e i).val.val
  have inj : Function.Injective q := by
    intro i j h
    exact e.injective (Subtype.ext (Subtype.ext (LargeArrayData.Atom.label.inj (Sum.inl.inj h))))
  refine ⟨point q 0, ?_, ?_, ?_⟩
  · let f : Fin 2 → Assign I → G.Node := ![fun v => G.indexNode (v 0), fun v => q (v 0)]
    have hf (i : Fin 2) : FiniteSupport (f i) := by
      fin_cases i
      · exact coordinate_support G.indexNode 0
      · exact coordinate_support q 0
    have he : (fun i => hullCast (f i) (hf i)) = ![G.upperPoint, point q 0] := by
      funext i
      fin_cases i <;> rfl
    have h := (hull_los (atomMem 5 (0 : Fin 2) 1) f hf).mpr (by
      have tail := (coordinate_eventually (CylinderInput.base : Ultrafilter I)
        0 (fun i => i₀ < i)).mpr (CylinderInput.tails i₀)
      apply tail.mono
      intro v hv
      have hmem := (G.link i₀ (v 0) hv).subset (e (v 0)).val.property
      simpa [f, q, mem_realize, membership_structure, LargeArrayData.auxiliaryMembership,
        LargeArrayData.indexNode, LargeArrayData.labelNode] using hmem)
    rw [he] at h
    simpa [InUpper, mem_realize] using h
  · -- The binary formula below uses the ground parameter a and the point q.
    let p := atomMem 7 (1 : Fin 2) 0
    let v : Fin 1 → G.Node := fun _ => G.labelNode a
    have hx := (ground_fiber_los p v (fun w => q (w 0)) (coordinate_support q 0)).mpr
      (Filter.Eventually.of_forall (fun w => by
        have h0 : (Fin.snoc v (q (w 0)) : Fin 2 → G.Node) 0 = G.labelNode a := by
          simp [Fin.snoc, v]
        have h1 : (Fin.snoc v (q (w 0)) : Fin 2 → G.Node) 1 = q (w 0) := by simp [Fin.snoc]
        change (atomMem 7 (1 : Fin 2) 0).Realize (Fin.snoc v (q (w 0)))
        rw [mem_realize, h0, h1, membership_structure]
        exact (e (w 0)).property))
    have h0 : (Fin.snoc (groundEmbedding ∘ v) (point q 0) : Fin 2 → G.FullAux) 0 =
        G.groundLabel a := by simp [Fin.snoc, v, groundLabel]
    have h1 : (Fin.snoc (groundEmbedding ∘ v) (point q 0) : Fin 2 → G.FullAux) 1 =
        point q 0 := by simp [Fin.snoc]
    change (atomMem 7 (1 : Fin 2) 0).Realize
      (Fin.snoc (groundEmbedding ∘ v) (point q 0)) at hx
    rw [mem_realize, h0, h1] at hx
    exact hx
  · intro h
    rw [translate_point] at h
    have eq := point_injective inj h
    omega

theorem ground_node_upper_iff (z : G.Node) :
    G.InUpper (groundEmbedding z) ↔ ∃ i : I, G.auxiliaryMembership 5 (G.indexNode i) z := by
  let f : Fin 2 → Assign I → G.Node := ![fun v => G.indexNode (v 0), fun _ => z]
  have hf (i : Fin 2) : FiniteSupport (f i) := by
    fin_cases i
    · exact coordinate_support G.indexNode 0
    · exact constant_support z
  have he : (fun i => hullCast (f i) (hf i)) = ![G.upperPoint, groundEmbedding z] := by
    funext i
    fin_cases i <;> rfl
  have read := hull_los (atomMem 5 (0 : Fin 2) 1) f hf
  rw [he] at read
  have h : G.InUpper (groundEmbedding z) ↔
      ∀ᶠ i in (↑(CylinderInput.base : Ultrafilter I) : Filter I),
        G.auxiliaryMembership 5 (G.indexNode i) z := by
    exact (by simpa [f, InUpper, mem_realize, membership_structure] using read :
      G.InUpper (groundEmbedding z) ↔
        ∀ᶠ v in (↑(chosenUF (I := I)) : Filter (Assign I)),
          G.auxiliaryMembership 5 (G.indexNode (v 0)) z).trans
      (coordinate_eventually (CylinderInput.base : Ultrafilter I) 0
        (fun i => G.auxiliaryMembership 5 (G.indexNode i) z))
  constructor
  · intro hz
    exact (h.mp hz).exists
  · rintro ⟨i, hi⟩
    obtain ⟨a, ha⟩ := (G.atNode_guard i z).mp hi
    have he : z = G.labelNode a.val := ha.symm
    rw [he]
    exact G.ground_label_upper i a.property

theorem fixed_upper_is_ground_label (y : G.FullAux)
    (upper : G.InUpper y) (fixed : translate (-1) y = y) :
    ∃ a : A, (∃ i : I, a ∈ (G.stage i).hull) ∧ G.groundLabel a = y := by
  obtain ⟨z, rfl⟩ := (translate_fixed_iff_ground y).mp fixed
  obtain ⟨i, hi⟩ := (G.ground_node_upper_iff z).mp upper
  obtain ⟨a, rfl⟩ := (G.atNode_guard i z).mp hi
  exact ⟨a.val, ⟨i, a.property⟩, rfl⟩

theorem ground_label_mem_iff (x a : A) :
    G.auxMem 7 (G.groundLabel x) (G.groundLabel a) ↔ m 1 x a := by
  have h := (groundEmbedding (I := I) (A := G.Node)).map_formula
    (atomMem 7 (0 : Fin 2) 1) ![G.labelNode x, G.labelNode a]
  have read : G.auxMem 7 (G.groundLabel x) (G.groundLabel a) ↔
      G.auxiliaryMembership 7 (G.labelNode x) (G.labelNode a) := by
    simp only [mem_realize, Function.comp_apply, membership_structure] at h
    exact h
  exact read.trans Iff.rfl

/-- HU in the full stage, stated in the language that remembers the shift. -/
def fullStageHU (x : G.FullAux) : Prop :=
  (ER.markedHUFormula G.upperPoint 0).sat (shiftMarked G.auxMem (shiftEquiv (-1))) x

theorem fullStageHU_read (x : G.FullAux) : G.fullStageHU x ↔ G.InUpper x ∧ ∃ t,
    G.InUpper t ∧ G.auxMem 7 x t ∧
      (∀ a b, G.InUpper a ∧ G.InUpper b ∧ G.auxMem 7 a b ∧ G.auxMem 7 b t → G.auxMem 7 a t) ∧
      ∀ a, G.InUpper a ∧ G.auxMem 7 a t → translate (-1) a = a :=
  ER.markedHUFormula_eval _ _ _ _ _

/-- Every label in a transitive HU witness, including the root,
is a small ground label. This works before any countable reduction. -/
theorem fullStageHU_ground_witness (x : G.FullAux) (hx : G.fullStageHU x) :
    ∃ t, G.InUpper x ∧ G.InUpper t ∧ G.auxMem 7 x t ∧
      (∀ a b, G.InUpper a ∧ G.InUpper b ∧ G.auxMem 7 a b ∧ G.auxMem 7 b t → G.auxMem 7 a t) ∧
      ∀ y, G.InUpper y → G.auxMem 7 y t →
        ∃ a : A, (∃ i : I, a ∈ (G.stage i).hull) ∧ #{z : A | m 1 z a} < δ ∧ G.groundLabel a = y := by
  obtain ⟨upper, t, ht, hxt, trans, fixed⟩ := (G.fullStageHU_read x).mp hx
  refine ⟨t, upper, ht, hxt, trans, fun y hy hyt => ?_⟩
  obtain ⟨a, ⟨i, hi⟩, rfl⟩ := G.fixed_upper_is_ground_label y hy (fixed y ⟨hy, hyt⟩)
  refine ⟨a, ⟨i, hi⟩, ?_, rfl⟩
  by_contra hn
  obtain ⟨z, hz, hza, moved⟩ := G.large_label_has_moved_upper_member i hi (le_of_not_gt hn)
  exact moved (fixed z ⟨hz, trans _ _ ⟨hz, hy, hza, hyt⟩⟩)

/-- Ground descendants by finite depth, including the root at depth zero. -/
def descendantsAt (m : Membership A) (a : A) : Nat → Set A
  | 0 => {a}
  | n+1 => ⋃ x ∈ descendantsAt m a n, {y | m 1 y x}

def HereditarilySmallGround (m : Membership A) (δ : Cardinal.{0}) (a : A) : Prop :=
  ∀ n x, x ∈ descendantsAt m a n → #{y : A | m 1 y x} < δ

omit [Nonempty A] in
private theorem next_descendant {a x y : A} {n : Nat}
    (hx : x ∈ descendantsAt m a n) (hy : m 1 y x) :
    y ∈ descendantsAt m a (n+1) :=
  Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, hy⟩⟩

theorem groundLabel_injective : Function.Injective G.groundLabel := by
  intro a b h
  exact Atom.label.inj (Sum.inl.inj ((groundEmbedding (I := I)).injective h))

/-- In the full ultrapower, all finite ground descendants of any HU root
have small extensions. No claim about the countable reduct's external
cardinalities is used. -/
theorem fullStageHU_hereditarily_small (x : G.FullAux) (hx : G.fullStageHU x) :
    ∃ a : A, (∃ i : I, a ∈ (G.stage i).hull) ∧ HereditarilySmallGround m δ a ∧ G.groundLabel a = x := by
  obtain ⟨t, upper, _, hxt, trans, witness⟩ := G.fullStageHU_ground_witness x hx
  obtain ⟨a, ⟨i, hi⟩, _, rfl⟩ := witness x upper hxt
  refine ⟨a, ⟨i, hi⟩, ?_, rfl⟩
  have step : ∀ n b, b ∈ descendantsAt m a n →
      b ∈ (G.stage i).hull ∧ G.auxMem 7 (G.groundLabel b) t := by
    intro n
    induction n with
    | zero =>
        intro b hb
        have eq : b = a := hb
        subst b
        exact ⟨hi, hxt⟩
    | succ n ih =>
        intro b hb
        obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hb
        obtain ⟨hc', hbc⟩ := Set.mem_iUnion.mp hc
        obtain ⟨hci, hct⟩ := ih c hc'
        have hcu := G.ground_label_upper i hci
        obtain ⟨d, _, hd, he⟩ := witness (G.groundLabel c) hcu hct
        have eq := G.groundLabel_injective he
        subst d
        have hbi := (G.stage i).smallMembers c hci hd b hbc
        exact ⟨hbi, trans _ _ ⟨G.ground_label_upper i hbi, hcu,
          (G.ground_label_mem_iff b c).mpr hbc, hct⟩⟩
  intro n b hb
  obtain ⟨hbi, hbt⟩ := step n b hb
  obtain ⟨c, _, hc, he⟩ := witness _ (G.ground_label_upper i hbi) hbt
  exact (G.groundLabel_injective he) ▸ hc

omit [CylinderInput I] in
private theorem descendants_stay_in_stage (i : I) {a : A} (ha : a ∈ (G.stage i).hull)
    (small : HereditarilySmallGround m δ a) :
    ∀ n, descendantsAt m a n ⊆ (G.stage i).hull := by
  intro n
  induction n with
  | zero => simpa [descendantsAt] using ha
  | succ n ih =>
      intro x hx
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
      obtain ⟨hyn, hxy⟩ := Set.mem_iUnion.mp hy
      exact (G.stage i).smallMembers y (ih hyn) (small n y hyn) x hxy

omit [CylinderInput I] [Nonempty A] in
private theorem descendants_card_small (regular : δ.IsRegular) (uncountable : Cardinal.aleph0 < δ)
    {a : A} (small : HereditarilySmallGround m δ a) :
    #(⋃ n, descendantsAt m a n) < δ := by
  apply (Cardinal.card_iUnion_lt_iff_forall_of_isRegular regular
    (by rwa [Cardinal.mk_nat])).mpr
  intro n
  induction n with
  | zero =>
      change #({a} : Set A) < δ
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans uncountable
  | succ n ih =>
      exact (Cardinal.card_biUnion_lt_iff_forall_of_isRegular regular ih).mpr (small n)

/-- Every hereditarily small ground root in a stage is HU in the full
measurable shifted diagram. The witness is obtained from actual ground
small-subset representation. -/
theorem hereditarily_small_fullStageHU
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    (regular : δ.IsRegular) (uncountable : Cardinal.aleph0 < δ)
    (i : I) {a : A} (ha : a ∈ (G.stage i).hull)
    (small : HereditarilySmallGround m δ a) : G.fullStageHU (G.groundLabel a) := by
  let S : Set A := ⋃ n, descendantsAt m a n
  have hsub : S ⊆ (G.stage i).hull := by
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact G.descendants_stay_in_stage i ha small n hn
  have hsCard : #S < δ := descendants_card_small regular uncountable small
  obtain ⟨t, hti, ht⟩ := (G.stage i).smallRep S hsub hsCard
  have htCard : #{x : A | m 1 x t} < δ := by
    have eq : {x : A | m 1 x t} = S := Set.ext ht
    rwa [eq]
  apply (G.fullStageHU_read _).mpr
  refine ⟨G.ground_label_upper i ha, G.groundLabel t, G.ground_label_upper i hti, ?_, ?_, ?_⟩
  · apply (G.ground_label_mem_iff a t).mpr
    exact (ht a).mpr (Set.mem_iUnion.mpr ⟨0, by simp [descendantsAt]⟩)
  · rintro x y ⟨_, _, hxy, hyt⟩
    obtain ⟨b, hbt, rfl⟩ := G.small_label_members_are_ground complete t htCard y hyt
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ((ht b).mp hbt)
    obtain ⟨c, hcb, rfl⟩ := G.small_label_members_are_ground complete b (small n b hn) x hxy
    exact (G.ground_label_mem_iff c t).mpr
      ((ht c).mpr (Set.mem_iUnion.mpr ⟨n+1, next_descendant hn hcb⟩))
  · intro x hx
    obtain ⟨b, _, rfl⟩ := G.small_label_members_are_ground complete t htCard x hx.2
    exact translate_ground (-1) (G.labelNode b)

theorem fullStageHU_iff_hereditarily_small
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    (regular : δ.IsRegular) (uncountable : Cardinal.aleph0 < δ) (x : G.FullAux) :
    G.fullStageHU x ↔
      ∃ a : A, (∃ i : I, a ∈ (G.stage i).hull) ∧ HereditarilySmallGround m δ a ∧ G.groundLabel a = x := by
  exact ⟨G.fullStageHU_hereditarily_small x, fun ⟨a, ⟨i, hi⟩, small, eq⟩ =>
    eq ▸ G.hereditarily_small_fullStageHU complete regular uncountable i hi small⟩

omit [Nonempty A] in
private theorem descendant_of_member {a x : A} {n : Nat}
    (h : x ∈ descendantsAt m a (n+1)) :
    ∃ b, m 1 b a ∧ x ∈ descendantsAt m b n := by
  induction n generalizing x with
  | zero =>
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
      obtain ⟨hey, hxy⟩ := Set.mem_iUnion.mp hy
      have eq : y = a := hey
      subst y
      exact ⟨x, hxy, rfl⟩
  | succ n ih =>
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
      obtain ⟨hyn, hxy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨b, hba, hyb⟩ := ih hyn
      exact ⟨b, hba, next_descendant hyb hxy⟩

omit [Nonempty A] in
theorem hereditarily_small_of_extension {a : A}
    (small : #{x : A | m 1 x a} < δ)
    (members : ∀ x, m 1 x a → HereditarilySmallGround m δ x) :
    HereditarilySmallGround m δ a := by
  intro n x hx
  cases n with
  | zero =>
      have eq : x = a := hx
      subst x
      exact small
  | succ n =>
      obtain ⟨b, hb, hdesc⟩ := descendant_of_member hx
      exact members b hb n x hdesc

/-- An HU extension in the full measurable hull is externally small. -/
theorem fullHU_extension_card_small
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    {X : G.FullAux} (hX : G.fullStageHU X) :
    #{y : G.FullAux | G.auxMem 7 y X} < δ := by
  obtain ⟨a, _, ha, rfl⟩ := G.fullStageHU_hereditarily_small X hX
  have small := ha 0 a (by simp [descendantsAt])
  have sub : {y : G.FullAux | G.auxMem 7 y (G.groundLabel a)} ⊆
      G.groundLabel '' {x : A | m 1 x a} := by
    intro y hy
    exact G.small_label_members_are_ground complete a small y hy
  exact (Cardinal.mk_le_mk_of_subset sub).trans_lt (Cardinal.mk_image_le.trans_lt small)

/-- Every small collection of HU labels in the full hull has an exact HU
representative. The regular stage bound puts all its ground labels in a
single stage, where the already constructed small-set law applies. -/
theorem fullHU_collect_small
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    (regular : δ.IsRegular) (uncountable : Cardinal.aleph0 < δ)
    (bound : ∀ J : Type, #J < δ → ∀ f : J → I, ∃ i, ∀ j, f j < i)
    (s : Set G.FullAux) (small : #s < δ) (hu : ∀ x ∈ s, G.fullStageHU x) :
    ∃ Y, G.fullStageHU Y ∧ ∀ x, G.auxMem 7 x Y ↔ x ∈ s := by
  classical
  have read (x : s) := G.fullStageHU_hereditarily_small x.val (hu x.val x.property)
  choose a stage ha exactA using read
  choose i hi using stage
  obtain ⟨k, hk⟩ := bound s small i
  let values := Set.range a
  have sub : values ⊆ (G.stage k).hull := by
    rintro _ ⟨x, rfl⟩
    exact (G.link (i x) k (hk x)).subset (hi x)
  have smallValues : #values < δ := Cardinal.mk_range_le.trans_lt small
  obtain ⟨b, hb, exactB⟩ := (G.stage k).smallRep values sub smallValues
  have smallB : #{x : A | m 1 x b} < δ := by
    have eq : {x : A | m 1 x b} = values := Set.ext exactB
    rwa [eq]
  have hbHU : HereditarilySmallGround m δ b := by
    apply hereditarily_small_of_extension smallB
    intro x hx
    obtain ⟨z, rfl⟩ := (exactB x).mp hx
    exact ha z
  refine ⟨G.groundLabel b, G.hereditarily_small_fullStageHU complete regular uncountable k hb hbHU, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, e⟩ := G.small_label_members_are_ground complete b smallB x hx
    obtain ⟨z, rfl⟩ := (exactB y).mp hy
    exact (e.symm.trans (exactA z)) ▸ z.property
  · intro hx
    have e : G.groundLabel (a ⟨x, hx⟩) = x := exactA ⟨x, hx⟩
    exact e ▸ (G.ground_label_mem_iff _ _).mpr ((exactB _).mpr ⟨⟨x, hx⟩, rfl⟩)

theorem fullStageHU_member {x X : G.FullAux}
    (hX : G.fullStageHU X) (hx : G.InUpper x) (mem : G.auxMem 7 x X) :
    G.fullStageHU x := by
  obtain ⟨hXu, t, ht, hXt, trans, fixed⟩ := (G.fullStageHU_read X).mp hX
  exact (G.fullStageHU_read x).mpr ⟨hx, t, ht, trans x X ⟨hx, hXu, mem, hXt⟩, trans, fixed⟩

/-- In the full measurable hull, an arbitrary external subset of any HU
extension is represented. This statement is made before countable reduction. -/
theorem fullHU_separation
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    (regular : δ.IsRegular) (uncountable : Cardinal.aleph0 < δ)
    (bound : ∀ J : Type, #J < δ → ∀ f : J → I, ∃ i, ∀ j, f j < i)
    (X : G.FullAux) (hX : G.fullStageHU X) (P : G.FullAux → Prop) :
    ∃ Y, G.fullStageHU Y ∧ ∀ x, G.auxMem 7 x Y ↔
      G.InUpper x ∧ G.auxMem 7 x X ∧ P x := by
  let s := {x : G.FullAux | G.InUpper x ∧ G.auxMem 7 x X ∧ P x}
  have sub : s ⊆ {x : G.FullAux | G.auxMem 7 x X} := fun _ h => h.2.1
  exact G.fullHU_collect_small complete regular uncountable bound s
    ((Cardinal.mk_le_mk_of_subset sub).trans_lt (G.fullHU_extension_card_small complete hX))
    (fun x hx => G.fullStageHU_member hX hx.1 hx.2.1)

/-- In the full measurable hull, even the range of an external function
from an HU set into the HU realm is represented by an HU label. -/
theorem fullHU_replacement
    (complete : CompleteBelow (CylinderInput.base : Ultrafilter I) δ)
    (regular : δ.IsRegular) (uncountable : Cardinal.aleph0 < δ)
    (bound : ∀ J : Type, #J < δ → ∀ f : J → I, ∃ i, ∀ j, f j < i)
    (X : G.FullAux) (hX : G.fullStageHU X)
    (f : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X} → G.FullAux)
    (hF : ∀ x, G.fullStageHU (f x)) :
    ∃ Y, G.fullStageHU Y ∧ ∀ y, G.auxMem 7 y Y ↔ ∃ x, f x = y := by
  have sub : {x : G.FullAux | G.InUpper x ∧ G.auxMem 7 x X} ⊆
      {x : G.FullAux | G.auxMem 7 x X} := fun _ h => h.2
  have source := (Cardinal.mk_le_mk_of_subset sub).trans_lt
    (G.fullHU_extension_card_small complete hX)
  exact G.fullHU_collect_small complete regular uncountable bound (Set.range f)
    (Cardinal.mk_range_le.trans_lt source) (fun _ ⟨x, hx⟩ => hx ▸ hF x)

section MeasurableOrdinal

omit [CylinderInput I] in
/-- Before the countable reduction the measurable ground array supports
even external Separation and Replacement on its HU sets. -/
theorem measurable_array_fullHU_schemes
    (G : LargeArrayData δ.ord.ToType m κ δ)
    (uncountable : Cardinal.aleph0 < δ) (U : Ultrafilter δ.ord.ToType)
    (complete : CompleteBelow U δ)
    (nonprincipal : ∀ a : δ.ord.ToType, ∀ᶠ b in (↑U : Filter δ.ord.ToType), b ≠ a) :
    letI : CylinderInput δ.ord.ToType :=
      ⟨U, measurable_ordinal_tails U uncountable.le complete nonprincipal⟩
    (∀ X : G.FullAux, G.fullStageHU X → ∀ P : G.FullAux → Prop,
      ∃ Y, G.fullStageHU Y ∧ ∀ x, G.auxMem 7 x Y ↔ G.InUpper x ∧ G.auxMem 7 x X ∧ P x) ∧
    (∀ X : G.FullAux, G.fullStageHU X →
      ∀ f : {x : G.FullAux // G.InUpper x ∧ G.auxMem 7 x X} → G.FullAux,
        (∀ x, G.fullStageHU (f x)) →
        ∃ Y, G.fullStageHU Y ∧ ∀ y, G.auxMem 7 y Y ↔ ∃ x, f x = y) := by
  letI : CylinderInput δ.ord.ToType :=
    ⟨U, measurable_ordinal_tails U uncountable.le complete nonprincipal⟩
  have regular := regular_of_measure U uncountable complete nonprincipal
  have bounded (J : Type) (small : #J < δ) (f : J → δ.ord.ToType) :
      ∃ i, ∀ j, f j < i := small_family_stage_bound regular small f
  exact ⟨G.fullHU_separation complete regular uncountable bounded,
    G.fullHU_replacement complete regular uncountable bounded⟩

end MeasurableOrdinal

end MLEST.HUInfinity.LargeArrayData

#print axioms MLEST.HUInfinity.LargeArrayData.small_label_members_are_ground
#print axioms MLEST.HUInfinity.LargeArrayData.large_label_has_moved_upper_member

#print axioms MLEST.HUInfinity.LargeArrayData.fullStageHU_ground_witness

#print axioms MLEST.HUInfinity.LargeArrayData.fullStageHU_iff_hereditarily_small

#print axioms MLEST.HUInfinity.LargeArrayData.fullHU_collect_small

#print axioms MLEST.HUInfinity.LargeArrayData.fullHU_separation
#print axioms MLEST.HUInfinity.LargeArrayData.fullHU_replacement

#print axioms MLEST.HUInfinity.LargeArrayData.measurable_array_fullHU_schemes
