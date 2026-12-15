import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586

theorem witt_prod_mem_lem_2 : IsWittPrimeProdLePred := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.witt_subspace_eq_zero_lem_4 β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, witt_eq_zero_lem_2 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, wittProdWittDef, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact witt_subspace_eq_of_witt_lem_10 hc (prime_eq_zero_lem_26 K) (h.nil β i) _

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
