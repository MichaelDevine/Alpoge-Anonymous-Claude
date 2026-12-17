import Proofs.MvPolynomial.MvpolyPolyFinrank14

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

theorem aux_lem_2352 : mvpolyDef_85 := by
  intro σ K _ S F R hR hRS h_step_41516
  obtain ⟨G, rfl⟩ := h_step_41516
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end aux_sym_5167.aux_sym_9444
