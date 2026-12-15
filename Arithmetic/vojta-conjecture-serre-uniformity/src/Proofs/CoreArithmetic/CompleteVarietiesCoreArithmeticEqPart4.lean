module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
public import Proofs.MatrixLinear.PolynomialRingsNs812AbelianHeights36
public import Proofs.PolynomialRings.PolynomialRingsNs812PolynomialRingsExists

@[expose] public section
namespace Arithmetic2.CompleteVarieties

theorem core_arithmetic_eq_lem_4984 : PolynomialRingsNs812 := by
  intro hK h_step_hyp_12012 h_step_hyp_15350 k _ _ V τ hτ
  obtain ⟨b⟩ := h_step_hyp_12012 k V.K V.dim (hK k V)
  obtain ⟨hT, deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩ := PolynomialRingsNs812.matrix_linear_eq_lem_10608 b h_step_hyp_15350 τ hτ
  exact ⟨fun f => PolynomialRingsNs812.polynomial_rings_exists_lem_800 hT f, deriv_sum_eq_of_coeff_lem, diff_deriv_eq_lem_12⟩

end Arithmetic2.CompleteVarieties
