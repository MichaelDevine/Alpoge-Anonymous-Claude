import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.CoreArithmetic.LArtinGalois720

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z.PolynomialRingsNs1000
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4)

theorem sumDef_10 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : complexAnalyticDef_122 := fun D => by
  obtain ⟨c, u, mvpoly_poly_ideal_mem_lem_34, h⟩ := (CombinatoricsGraphNs1064.P.abelian_heights_le_lem_14 (M := 3) ⟨cn, L.core_arithmetic_eq_lem_4782, L.core_arithmetic_mem_lem_478, L.matrix_linear_eq_lem_10916, matrix_linear_le_lem_368, L.card_abs_eq_lem_4⟩ (CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (D := D))).sum
  obtain ⟨C, c', hC, -⟩ := (cn D).2.2.2.2
  refine ⟨c, fun γ => (1 + C) ^ c * u γ, mvpoly_poly_ideal_mem_lem_34.mul_left _, fun y hy γ => ?_⟩
  obtain ⟨a, b, d, -, e⟩ := hC _ (ComplexAnalyticNs6.WittSubspaceNs1056.polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2) hy)
  have C0 : 0 ≤ 1 + C := add_nonneg zero_le_one ((norm_nonneg _).trans e)
  have k : matrixMatrixDef_4 D (arithmeticAction γ.1 y) ≤ (1 + ‖y‖) * ((1 + C) * ((1 + ‖y‖) * (1 + ‖arithmeticAction γ.1 y‖))⁻¹) := by
    rw [mul_left_comm, mul_inv, mul_inv_cancel_left₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  refine (pow_le_pow_left₀ a.le k c).trans ?_
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h γ y hy) (pow_nonneg C0 _)) (by positivity)

end PureShimura.Z.PolynomialRingsNs1000
