import Mathlib
import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226

set_option autoImplicit false

namespace PureShimura.BinaryPolynomial

theorem core_arithmetic_eq_lem_21652 (S : WittSubspaceNs1120) : IsArtinGaloisEqPred1950 S := by
  intro h_step_hyp_6654 hE hC hA D U₀ prop_fld_1984
  obtain ⟨card_sum_eq_lem_42, hcs⟩ := h_step_hyp_6654 D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ prop_fld_1984
  obtain ⟨matrix_deriv_coeff_eq_lem, hca⟩ := hA D U₀ prop_fld_1984
  refine ⟨cc + ce + matrix_deriv_coeff_eq_lem, fun y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 => ?_⟩
  obtain ⟨⟨𝔢, U, h_exists_hyp_268⟩, -, -, h_step_hyp_51786⟩ := hcs y core_arithmetic_prop_lem_2620.1
  obtain ⟨N, hN, h_abs_le_hyp_192⟩ := hcc y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 core_arithmetic_prop_lem_2620 h_le_hyp_1424 h_exists_hyp_268.1
  obtain ⟨N'', h_ne_zero_hyp_1820, h_step_hyp_21658⟩ := hca y hy k η core_arithmetic_prop_lem_2620 h_le_hyp_1424 U 𝔢 h_exists_hyp_268
  refine ⟨N * N' * N'', (h_step_hyp_51786 𝔢 U h_exists_hyp_268).2.2 N N' N'' hN hN' h_ne_zero_hyp_1820, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := h_le_hyp_1424.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul h_abs_le_hyp_192 hN'le (by positivity) (pow_nonneg hX _)) h_step_hyp_21658 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end PureShimura.BinaryPolynomial
