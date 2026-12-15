import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.PolynomialRingsNs736CoreArithmeticExists
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736
open Matrix
open MatrixLinearNs2372 (matrixMatrixDef_80 ConvexMeasureNs1494)

theorem matrix_linear_le_lem_790 : matrix_linear_exists_lem_1118 := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have ArtinGaloisNs1956 : 1 ≤ R := by unfold ContainsSpecialLinear at hR; omega
  have CoreArithmeticNs3162 : (0 : ℝ) < R := by exact_mod_cast ArtinGaloisNs1956
  obtain ⟨C, hC, H⟩ := MatrixLinearNs2372.matrix_linear_eq_lem_5724 κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have matrix_linear_eq_lem_9940 : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (matrixMatrixDef_80 Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * matrixMatrixDef_80 Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, matrix_linear_eq_lem_9940]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have MatrixLinearSizeNs : (matrixMatrixDef_80 Z * matrixMatrixDef_80 Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (matrixMatrixDef_80 Z), nonsing_inv_mul_cancel_left _ _ u]
      exact MatrixLinearSizeNs) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast core_arithmetic_le_lem_1042 (k := 5) ArtinGaloisNs1956 le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end PureShimuraBounds.PolynomialRingsNs736
