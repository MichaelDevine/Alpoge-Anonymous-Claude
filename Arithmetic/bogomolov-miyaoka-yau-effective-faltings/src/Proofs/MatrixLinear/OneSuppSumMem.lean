import Proofs.WittSubspace.OneRingAbelianHeightsLe
import Proofs.WittSubspace.WittSubspaceNs1056Prime130

noncomputable section
namespace Arithmetic2.Flat.One
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm
open Arithmetic2.WittSubspaceNs82
open Arithmetic2.WittSubspaceNs82.WittSubspaceNs1056 (primeDef_202)
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

open WittSubspaceNs228 in
theorem supp_sum_mem_lem_60 : WittSubspaceNs228 := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (primeDef_202 p (primeDef_54 2 (m + 1)))),
      weightedHomogeneousComponent (primeDef_202 p (primeDef_54 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (primeDef_202 p (primeDef_54 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_le_hyp_12420
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N h_le_hyp_12420)
  rw [← hsum, ArtinGaloisNs134, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => witt_subspace_eq_of_weighted_homog_lem hr f hk _ N (WittSubspaceNs1056.witt_subspace_eq_lem_2402 _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end Arithmetic2.Flat.One
