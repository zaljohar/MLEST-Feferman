import MLEST.HUInfinity.SheafTopos

/-!
# Audit of the complete represented HU sheafification and topos endpoint

This module prints the final theorem, its represented-input and
unique-factorization interfaces, and the Lean axiom dependencies of the
main construction results. It adds no axiom or mathematical hypothesis.

The endpoint includes the actual represented categories, bundled
adjunction, finite-limit preservation, and elementary-topos component
instances. All the additional structures are proved from the original
represented HU-site inputs.
-/

#check MLEST.HUInfinity.Sheafification.PresheafOn
#check MLEST.HUInfinity.Sheafification.TopologyOn
#check MLEST.HUInfinity.Sheafification.Matching
#check MLEST.HUInfinity.Sheafification.IsSheaf
#check MLEST.HUInfinity.Sheafification.NaturalCode
#check MLEST.HUInfinity.Sheafification.CompositeCode
#check MLEST.HUInfinity.Sheafification.SheafificationAt
#check MLEST.HUInfinity.Sheafification.SheafificationAt.universal
#check MLEST.HUInfinity.Sheafification.HasSheafification
#check MLEST.HUInfinity.Sheafification.hu_has_sheafification
#check MLEST.HUInfinity.Sheafification.HUSite
#check MLEST.HUInfinity.Sheafification.HUPresheaf
#check MLEST.HUInfinity.Sheafification.HUSheaf
#check MLEST.HUInfinity.Sheafification.sheafificationFunctor
#check MLEST.HUInfinity.Sheafification.sheafificationAdjunction
#check MLEST.HUInfinity.Sheafification.sheafification_preservesFiniteLimits
#check MLEST.HUInfinity.Sheafification.huSheaf_hasFiniteLimits
#check MLEST.HUInfinity.Sheafification.huSheaf_cartesian
#check MLEST.HUInfinity.Sheafification.huSheaf_monoidalClosed
#check MLEST.HUInfinity.Sheafification.huSheafClassifier
#check MLEST.HUInfinity.Sheafification.huSheaf_hasSubobjectClassifier
#check MLEST.HUInfinity.Sheafification.hu_sheaf_topos
#check MLEST.HUInfinity.Sheafification.hu_sheafification_complete

#print MLEST.HUInfinity.Sheafification.HasSheafification
#print MLEST.HUInfinity.Sheafification.SheafificationAt
#print MLEST.HUInfinity.Sheafification.HUSite
#print MLEST.HUInfinity.Sheafification.IsElementaryTopos
#print MLEST.HUInfinity.Sheafification.HUSheafificationComplete

#print axioms MLEST.HUInfinity.SheafQuotients.hu_effective_quotient
#print axioms MLEST.HUInfinity.Sheafification.hu_plus_presheaf
#print axioms MLEST.HUInfinity.Sheafification.plus_isSeparated
#print axioms MLEST.HUInfinity.Sheafification.plus_isSheaf_of_separated
#print axioms MLEST.HUInfinity.Sheafification.hu_double_plus_sheaf
#print axioms MLEST.HUInfinity.Sheafification.plus_universal
#print axioms MLEST.HUInfinity.Sheafification.hu_has_sheafification
#print axioms MLEST.HUInfinity.Sheafification.sheafificationAdjunction
#print axioms MLEST.HUInfinity.Sheafification.huPresheaf_hasFiniteLimits
#print axioms MLEST.HUInfinity.Sheafification.huSheaf_hasFiniteLimits
#print axioms MLEST.HUInfinity.Sheafification.plus_terminal_fiber
#print axioms MLEST.HUInfinity.Sheafification.plus_product_fiber
#print axioms MLEST.HUInfinity.Sheafification.plus_equalizer_fiber
#print axioms MLEST.HUInfinity.Sheafification.huPlus_preservesFiniteLimits
#print axioms MLEST.HUInfinity.Sheafification.huDoublePlusReflectionIso
#print axioms MLEST.HUInfinity.Sheafification.sheafification_preservesFiniteLimits
#print axioms MLEST.HUInfinity.Sheafification.huExponentialAdjunction
#print axioms MLEST.HUInfinity.Sheafification.huPresheaf_monoidalClosed
#print axioms MLEST.HUInfinity.Sheafification.huSheaf_monoidalClosed
#print axioms MLEST.HUInfinity.Sheafification.omegaSheaf
#print axioms MLEST.HUInfinity.Sheafification.characteristic_closed
#print axioms MLEST.HUInfinity.Sheafification.characteristic_isPullback
#print axioms MLEST.HUInfinity.Sheafification.characteristic_unique_map
#print axioms MLEST.HUInfinity.Sheafification.huSheafClassifier
#print axioms MLEST.HUInfinity.Sheafification.hu_sheaf_topos
#print axioms MLEST.HUInfinity.Sheafification.hu_sheafification_complete
