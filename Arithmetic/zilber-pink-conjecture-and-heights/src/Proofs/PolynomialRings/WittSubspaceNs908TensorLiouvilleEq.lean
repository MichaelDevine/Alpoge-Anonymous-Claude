import Proofs.WittSubspace.WittSubspaceNs908InfPlaceFinrank

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908
open MvPolynomial

theorem IsTensorLiouvilleEqPred8 : MvpolyPolyStruct384 := by
  intro ι s R R' _ _ σ w E U
  unfold mvpolyPolySuppDef_24
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908
