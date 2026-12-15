import Proofs.MatrixLinear.CoreArithmeticNs2332MatrixLinearNs442

set_option autoImplicit false
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
open PureShimura PureShimura.PolynomialRingsNs280 Matrix PureShimura.L PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem complex_analytic_eq_of_mvpoly_poly_lem_2 (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (x : IsPolynomialRingsEqPred490 H.n ℝ) : ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x) * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * ad H.L ℝ x := by
  induction (matrix_linear_mem_lem_2534 : x ∈ _) using Submodule.span_induction with
  | mem x b =>
    obtain ⟨x, -, rfl⟩ := b
    rw [matrix_eq_lem_1592, matrix_eq_lem_2154, matrix_eq_lem_2154, ← matrix_eq_lem_2850, ← a, matrix_eq_lem_2850]
  | zero => simp [sum_eq_zero_lem_176]
  | add x z _ _ a b => rw [mulVec_add, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_eq_lem_650 a b]
  | smul c x _ a => rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, matrix_eq_lem_384 c a]
end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
