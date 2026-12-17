import Proofs.NumberField.NumberFieldPlaceMvpoly8

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open MvPolynomial

theorem aux_decl_402 : mvpolyRingHomDef_17 := by
  intro ι s R R' _ _ σ w E U
  unfold aux_decl_569
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end aux_sym_5167.aux_sym_10058.AuxNs5223
