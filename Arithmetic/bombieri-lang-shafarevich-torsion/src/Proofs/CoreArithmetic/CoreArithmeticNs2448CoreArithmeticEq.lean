import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearIff
import Proofs.CoreArithmetic.CoreArithmeticNs3592MatrixEq460

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs2448
open Matrix Complex
variable {g : ℕ}

private theorem core_arithmetic_eq_zero_lem_284 (τ : ArtinGaloisNs1088 g) : matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * matrixDef_106 τ = τ - IsPolynomialRingsExistsPred102 τ := by
  simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem det_eq_lem_264 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : (τ - IsPolynomialRingsExistsPred102 τ)⁻¹ * (τ - IsPolynomialRingsExistsPred102 τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have h_step_hyp_19990 : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - IsPolynomialRingsExistsPred102 τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← core_arithmetic_eq_zero_lem_284, CoreArithmeticNs3592.matrix_eq_lem_1234, Matrix.smul_mul, Matrix.mul_smul, h_step_hyp_19990, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem core_arithmetic_eq_lem_7754 (τ₀ s : ArtinGaloisNs1088 g) :
    toC (matrixLinearDef_416 τ₀ s) * matrixDef_106 τ₀ = matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * (s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) := by
  rw [CoreArithmeticNs3592.core_arithmetic_eq_lem_12742, Matrix.add_mul, CoreArithmeticNs3592.core_arithmetic_eq_lem_1248]
  simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_assoc, CoreArithmeticNs3592.core_arithmetic_eq_zero_lem_452, Matrix.mul_zero, add_zero, core_arithmetic_eq_zero_lem_284]

private theorem core_arithmetic_eq_of_det_lem_18 {τ₀ s : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g)
    (hd : ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + matrixLinearDef_416 τ₀ s) * matrixDef_106 τ₀ = matrixDef_106 (matrixLinearDef_1386 τ₀ s) * (1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) := by
  have h1 := det_eq_lem_264 h
  have h2 : ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹ * ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) = τ₀ - IsPolynomialRingsExistsPred102 τ₀ := by
    have : 1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀) = ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s) * (τ₀ - IsPolynomialRingsExistsPred102 τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : matrixLinearDef_1386 τ₀ s * (1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) = τ₀ + IsPolynomialRingsExistsPred102 τ₀ * (s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀)) := by
    rw [matrixLinearDef_1386, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [CoreArithmeticNs3592.core_arithmetic_eq_lem_2430, CoreArithmeticNs3592.core_arithmetic_lt_lem_194, Matrix.add_mul, Matrix.one_mul, core_arithmetic_eq_lem_7754]
  simp only [matrixDef_106, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem core_arithmetic_eq_lem_2554 {τ₀ : ArtinGaloisNs1088 g} (h : τ₀ ∈ absDef_314 g) {s : ArtinGaloisNs1088 g} (hs : s ∈ matrix_linear_eq_lem_10600 τ₀) :
    artinGaloisDef_132 (matrixLinearDef_1386 τ₀ s) * (1 + matrixLinearDef_416 τ₀ s) = (1 + matrixLinearDef_416 τ₀ s) * artinGaloisDef_132 τ₀ := by
  obtain ⟨hu, -, hd⟩ := (matrix_linear_eq_lem_1422 g τ₀ h).2.1 s hs
  have key := core_arithmetic_eq_of_det_lem_18 h hd
  apply CoreArithmeticNs3592.core_arithmetic_eq_lem_10610 h
  have lhs : toC (artinGaloisDef_132 (matrixLinearDef_1386 τ₀ s) * (1 + matrixLinearDef_416 τ₀ s)) * matrixDef_106 τ₀ =
      I • (matrixDef_106 (matrixLinearDef_1386 τ₀ s) * (1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀))) := by
    rw [CoreArithmeticNs3592.matrix_eq_lem_460, Matrix.mul_assoc, key, ← Matrix.mul_assoc, CoreArithmeticNs3592.core_arithmetic_mem_lem_620 hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + matrixLinearDef_416 τ₀ s) * artinGaloisDef_132 τ₀) * matrixDef_106 τ₀ =
      I • (matrixDef_106 (matrixLinearDef_1386 τ₀ s) * (1 + s * (τ₀ - IsPolynomialRingsExistsPred102 τ₀))) := by
    rw [CoreArithmeticNs3592.matrix_eq_lem_460, Matrix.mul_assoc, CoreArithmeticNs3592.core_arithmetic_mem_lem_620 h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end MatrixLinearNs2372.CoreArithmeticNs2448
