import MLEST.HUInfinity.ChangeOfSiteSheafEquivalence

open MLEST MLEST.CompositionArithmetic MLEST.CompositionArithmetic.InternalCat
open MLEST.HUInfinity.Sheafification MLEST.HUInfinity.ChangeOfSite CategoryTheory

variable {A : Type} {m : Membership A}

-- S1: the sheaf predicate quantifies over carrier-coded matching graphs.
example (S : HUSite m) (F : HUPresheaf S) :
    IsSheaf m S.cat S.topology F.code ↔
      ∀ c s q : A, Covers m S.topology c s → Matching m S.cat F.code c s q →
        ∃! x, Amalgamates m S.cat F.code c s q x := Iff.rfl

-- S2: the over-sheaf subcategory predicate is exactly domain sheafness.
example (S : HUSite m) (F : HUPresheaf S) (X : HUOver S F) :
    overSheafProperty S F X ↔ IsSheaf m S.cat S.topology X.obj.code := Iff.rfl

-- S3: representation and comprehension evidence for moving matching graphs.
#print axioms element_to_total_graph_exists
#print axioms total_to_element_graph_exists
#print axioms element_matching_to_total_exists

-- S4: site laws coexist for one choice of labels in the same carrier.
example (S : HUSite m) (F : HUPresheaf S) :
    ∃ E : ElementSiteLabels S F,
      CatLaws m E.graph.fields ∧ TopologyOn m E.graph.fields E.topology :=
  category_of_elements_site_exists S F

-- S5: reconstruction and both directions of gluing in the sheaf scope.
#print axioms reconstructedSliceIso
#print axioms secondReconstructionIso
#print axioms sheaf_total_of_sheaf
#print axioms sheaf_element_of_sheaf_total

-- S6: dependency and hypothesis inventory.
#print axioms represented_sheaf_condition_iff
#print axioms represented_sheaf_iso_iff
#print axioms representedSheafSliceEquivalenceAt

-- S7: endpoint correspondence with the represented sheaf slice.
noncomputable example (S : HUSite m) (F : HUSheaf S) :
    HUSheaf (categoryOfElementsSite S F.obj) ≌ HUOverSheaf S F.obj :=
  representedSheafSliceEquivalenceAt S F

#print axioms sheaf_triangle
