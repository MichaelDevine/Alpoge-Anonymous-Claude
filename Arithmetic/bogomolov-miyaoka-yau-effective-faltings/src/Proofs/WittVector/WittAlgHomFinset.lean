import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496

theorem aux_lem_25319 : wittAlgHomPrimeDef_2 := by
  intro p _ ι _ dep c K _ _ A _ _ F D n h hc β ξ M hM
  have h1 : ∏ i ∈ Finset.range (D + (β.1.2 + 1)),
      wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p i ξ)) (n β i) =
      ∏ i ∈ Finset.range M, wittFinsetCoeffDef_4 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittDef_14 p i ξ)) (n β i) := by
    refine Finset.prod_subset (Finset.range_mono (by omega)) fun i _ hi => ?_
    have h0 : n β i ^ p ^ 0 = 0 := h.aux_eq_zero_lem_14 β (by simp only [Finset.mem_range] at hi; omega)
    rw [pow_zero, pow_one] at h0
    rw [h0, eq_of_witt_lem_9 hc.zero]
  rw [← h1, Finset.prod_range_add, mul_right_comm, wittAlgHomFinsetDef, ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
  intro i _
  rw [map_neg]
  exact eq_of_witt_lem_5 hc (aux_eq_zero_lem_915 K) (h.nil β i) _

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
