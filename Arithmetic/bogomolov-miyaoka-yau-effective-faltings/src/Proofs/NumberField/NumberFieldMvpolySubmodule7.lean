import Proofs.WittVector.WittNumberFieldMvpolyLe6
import Proofs.WittVector.WittMvpolySubmodule52

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_sym_8158)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

open AuxNs1535 in
theorem aux_lem_32158 : AuxNs1535 := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (aux_sym_8158 p (auxDef_2553 2 (m + 1)))),
      weightedHomogeneousComponent (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (aux_sym_8158 p (auxDef_2553 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra h_step_44574
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N h_step_44574)
  rw [← hsum, AuxNs562, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => finset_lem_15 hr f hk _ N (aux_sym_9507.aux_lem_22338 _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end aux_sym_5167.Flat.One
