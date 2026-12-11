import MLEST.HUInfinity.ChangeOfSiteSheafEquivalence

/-!
# Auditing the represented change-of-site sheaf equivalence

This audit must be run by the actual Lean 4.36.0 kernel with mathlib v4.36.0.
Its mere presence in an archive is NOT evidence of successful compilation.
-/

open MLEST.HUInfinity.ChangeOfSite

#check representedPresheafSliceEquivalence
#check total_fiber_triangle
#check sheaf_total_of_sheaf
#check sheaf_element_of_sheaf_total
#check represented_sheaf_condition_iff
#check represented_sheaf_iso_iff
#check sheafTotalFunctor
#check sheafFiberFunctor
#check sheafUnitNatIso
#check sheafCounitNatIso
#check sheaf_triangle
#check representedSheafSliceEquivalence
#check representedSheafSliceEquivalenceAt

#print axioms represented_sheaf_condition_iff
#print axioms representedSheafSliceEquivalenceAt
