import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs3592
open Matrix Complex
variable {g : ℕ}

theorem matrix_eq_lem_460 (A B : AbelianHeightsNs14 g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem core_arithmetic_eq_lem_2430 (A B : AbelianHeightsNs14 g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem matrix_linear_eq_lem_13344 (A B : AbelianHeightsNs14 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem core_arithmetic_lt_lem_194 : toC (1 : AbelianHeightsNs14 g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem core_arithmetic_eq_lem_19822 (A : AbelianHeightsNs14 g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem matrix_inj_abs_lt_lem : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem matrix_inj_eq_lem_20 : Function.Injective (toC : AbelianHeightsNs14 g ℝ → AbelianHeightsNs14 g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem core_arithmetic_eq_lem_7464 (A : AbelianHeightsNs14 g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem core_arithmetic_eq_lem_14122 (τ : ArtinGaloisNs1088 g) : IsPolynomialRingsExistsPred102 (IsPolynomialRingsExistsPred102 τ) = τ := by
  ext i j; simp [IsPolynomialRingsExistsPred102]

theorem matrix_abs_lt_lem_40 (τ : ArtinGaloisNs1088 g) : (matrixDef_106 τ).map (starRingEnd ℂ) = matrixDef_106 (IsPolynomialRingsExistsPred102 τ) := by
  ext i j; rcases i with i | i <;> simp [matrixDef_106, IsPolynomialRingsExistsPred102]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem matrix_abs_eq_zero_lem_14 (τ : ArtinGaloisNs1088 g) : (matrixDef_792 τ).map (starRingEnd ℂ) = matrixDef_792 (IsPolynomialRingsExistsPred102 τ) := by
  ext i j; rcases j with j | j <;> simp [matrixDef_792, IsPolynomialRingsExistsPred102]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem core_arithmetic_eq_zero_lem_452 (τ : ArtinGaloisNs1088 g) : matrixDef_792 τ * matrixDef_106 τ = 0 := by
  simp [matrixDef_792, matrixDef_106, fromCols_mul_fromRows]

theorem matrix_eq_lem_1234 (τ : ArtinGaloisNs1088 g) : matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * matrixDef_106 τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [IsPolynomialRingsExistsPred102, Complex.ext_iff]; ring

theorem matrix_eq_lem_1864 (τ : ArtinGaloisNs1088 g) : matrixDef_792 τ * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [matrixDef_792, matrixDef_106, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [IsPolynomialRingsExistsPred102, Complex.ext_iff]; ring

private theorem matrix_linear_eq_lem_11798 {κ : Type} [Fintype κ] (A : AbelianHeightsNs14 g ℝ) (M : Matrix (artinGaloisDef_1040 g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, core_arithmetic_eq_lem_7464]

private theorem core_arithmetic_eq_of_matrix_lem_710 {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem core_arithmetic_eq_lem_3002 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem core_arithmetic_eq_lem_17530 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem matrix_linear_lt_lem_414 (τ : ArtinGaloisNs1088 g) : IsPolynomialRingsExistsPred102 τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [IsPolynomialRingsExistsPred102, Complex.ext_iff]; ring

theorem split {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) :
    matrixDef_106 τ * ((τ.map im)⁻¹).map ofReal * matrixDef_792 (IsPolynomialRingsExistsPred102 τ) -
      matrixDef_106 (IsPolynomialRingsExistsPred102 τ) * ((τ.map im)⁻¹).map ofReal * matrixDef_792 τ = (2 * I) • 1 := by
  have hWY := core_arithmetic_eq_lem_3002 h
  have hYW := core_arithmetic_eq_lem_17530 h
  have h_step_hyp_18968 : ∀ M : ArtinGaloisNs1088 g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [matrixDef_106, matrixDef_792, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [matrix_linear_lt_lem_414 τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, h_step_hyp_18968, Matrix.mul_one, smul_zero] <;> abel

theorem core_arithmetic_mem_lem_620 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : toC (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ :=
  (((matrix_linear_eq_lem_7998 g).1 τ h).2.2.2.2 (artinGaloisDef_132 τ)).2 rfl

theorem core_arithmetic_eq_lem_21570 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : toC (artinGaloisDef_132 τ) * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) = (-I) • matrixDef_106 (IsPolynomialRingsExistsPred102 τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (core_arithmetic_mem_lem_620 h)
  simp only [matrix_linear_eq_lem_11798, core_arithmetic_eq_of_matrix_lem_710, matrix_abs_lt_lem_40, Complex.conj_I] at e
  exact e

theorem core_arithmetic_eq_lem_5132 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ) = I • matrixDef_792 (IsPolynomialRingsExistsPred102 τ) := by
  have key : (2 * I) • (matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ)) = (2 * I) • (I • matrixDef_792 (IsPolynomialRingsExistsPred102 τ)) := by
    rw [← Matrix.mul_one (matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ)), ← Matrix.mul_smul, ← split h]
    have e1 : matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ) * (matrixDef_106 τ * ((τ.map im)⁻¹).map ofReal * matrixDef_792 (IsPolynomialRingsExistsPred102 τ)) =
        I • ((2 * I) • matrixDef_792 (IsPolynomialRingsExistsPred102 τ)) := by
      rw [show matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ) * (matrixDef_106 τ * ((τ.map im)⁻¹).map ofReal * matrixDef_792 (IsPolynomialRingsExistsPred102 τ)) =
        matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * (toC (artinGaloisDef_132 τ) * matrixDef_106 τ) * ((τ.map im)⁻¹).map ofReal * matrixDef_792 (IsPolynomialRingsExistsPred102 τ) by
          simp only [Matrix.mul_assoc]]
      rw [core_arithmetic_mem_lem_620 h, Matrix.mul_smul, matrix_eq_lem_1234, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, core_arithmetic_eq_lem_17530 h]; simp
    have e2 : matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ) * (matrixDef_106 (IsPolynomialRingsExistsPred102 τ) * ((τ.map im)⁻¹).map ofReal * matrixDef_792 τ) = 0 := by
      rw [show matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * toC (artinGaloisDef_132 τ) * (matrixDef_106 (IsPolynomialRingsExistsPred102 τ) * ((τ.map im)⁻¹).map ofReal * matrixDef_792 τ) =
        matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * (toC (artinGaloisDef_132 τ) * matrixDef_106 (IsPolynomialRingsExistsPred102 τ)) * ((τ.map im)⁻¹).map ofReal * matrixDef_792 τ by
          simp only [Matrix.mul_assoc]]
      rw [core_arithmetic_eq_lem_21570 h, Matrix.mul_smul, core_arithmetic_eq_zero_lem_452]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem core_arithmetic_eq_lem_22880 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : matrixDef_792 τ * toC (artinGaloisDef_132 τ) = (-I) • matrixDef_792 τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (core_arithmetic_eq_lem_5132 h)
  simp only [Matrix.map_mul, core_arithmetic_eq_lem_7464, core_arithmetic_eq_of_matrix_lem_710, matrix_abs_eq_zero_lem_14, core_arithmetic_eq_lem_14122,
    Complex.conj_I] at e
  exact e

theorem core_arithmetic_eq_lem_10610 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {A B : AbelianHeightsNs14 g ℝ}
    (hAB : toC A * matrixDef_106 τ = toC B * matrixDef_106 τ) : A = B := by
  have hc : toC A * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) = toC B * matrixDef_106 (IsPolynomialRingsExistsPred102 τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [matrix_linear_eq_lem_11798, matrix_abs_lt_lem_40] at e
    exact e
  apply matrix_inj_eq_lem_20
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem core_arithmetic_eq_lem_12742 (τ s : ArtinGaloisNs1088 g) : toC (matrixLinearDef_416 τ s) = IsMvpolyPolyMvpolyLePred2 τ s + (IsMvpolyPolyMvpolyLePred2 τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, matrixLinearDef_416, Complex.add_conj]

theorem core_arithmetic_eq_lem_1248 (τ s : ArtinGaloisNs1088 g) :
    (IsMvpolyPolyMvpolyLePred2 τ s).map (starRingEnd ℂ) = matrixDef_106 τ * s.map (starRingEnd ℂ) * matrixDef_792 τ := by
  simp only [IsMvpolyPolyMvpolyLePred2, Matrix.map_mul, matrix_abs_lt_lem_40, matrix_abs_eq_zero_lem_14, core_arithmetic_eq_lem_14122]

theorem supp_sum_mem_lem_38 (τ s : ArtinGaloisNs1088 g) : matrixDef_792 τ * toC (matrixLinearDef_416 τ s) * matrixDef_106 τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [core_arithmetic_eq_lem_12742, core_arithmetic_eq_lem_1248, Matrix.mul_add, Matrix.add_mul]
  have e1 : matrixDef_792 τ * IsMvpolyPolyMvpolyLePred2 τ s * matrixDef_106 τ =
      (matrixDef_792 τ * matrixDef_106 (IsPolynomialRingsExistsPred102 τ)) * s * (matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * matrixDef_106 τ) := by simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_assoc]
  have e2 : matrixDef_792 τ * (matrixDef_106 τ * s.map (starRingEnd ℂ) * matrixDef_792 τ) * matrixDef_106 τ =
      (matrixDef_792 τ * matrixDef_106 τ) * s.map (starRingEnd ℂ) * (matrixDef_792 τ * matrixDef_106 τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, core_arithmetic_eq_zero_lem_452, matrix_eq_lem_1864, matrix_eq_lem_1234]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem matrix_mem_lem_240 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) : toC (artinGaloisDef_132 τ) * IsMvpolyPolyMvpolyLePred2 τ s = (-I) • IsMvpolyPolyMvpolyLePred2 τ s := by
  simp only [IsMvpolyPolyMvpolyLePred2, ← Matrix.mul_assoc, core_arithmetic_eq_lem_21570 h, Matrix.smul_mul]

theorem matrix_eq_lem_1914 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (s : ArtinGaloisNs1088 g) : IsMvpolyPolyMvpolyLePred2 τ s * toC (artinGaloisDef_132 τ) = I • IsMvpolyPolyMvpolyLePred2 τ s := by
  simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_assoc, core_arithmetic_eq_lem_5132 h, Matrix.mul_smul]

theorem matrix_eq_lem_66 (τ s t : ArtinGaloisNs1088 g) : IsMvpolyPolyMvpolyLePred2 τ (s + t) = IsMvpolyPolyMvpolyLePred2 τ s + IsMvpolyPolyMvpolyLePred2 τ t := by
  simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_add, Matrix.add_mul]

theorem matrix_eq_lem_1138 (τ s : ArtinGaloisNs1088 g) (c : ℂ) : IsMvpolyPolyMvpolyLePred2 τ (c • s) = c • IsMvpolyPolyMvpolyLePred2 τ s := by
  simp only [IsMvpolyPolyMvpolyLePred2, Matrix.mul_smul, Matrix.smul_mul]

end MatrixLinearNs2372.CoreArithmeticNs3592
