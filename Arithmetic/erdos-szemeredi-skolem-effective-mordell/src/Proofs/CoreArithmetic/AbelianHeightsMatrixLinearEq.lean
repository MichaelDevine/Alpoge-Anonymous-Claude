module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix260

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma matrix_linear_eq_of_matrix_lem_536 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map ((↑) : ℤ → ℂ) = X.map (↑) * Y.map (↑) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma core_arithmetic_eq_of_matrix_lem_76 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X + Y).map ((↑) : ℤ → ℂ) = X.map (↑) + Y.map (↑) :=
  Matrix.map_add _ Int.cast_add X Y

private lemma core_arithmetic_eq_of_matrix_lem_302 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₁ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma core_arithmetic_eq_of_matrix_lem_740 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₂ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma core_arithmetic_eq_of_matrix_lem_410 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₁ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma core_arithmetic_eq_of_matrix_lem_144 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₂ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma core_arithmetic_eq_of_matrix_det_lem_32 (P Q : Matrix (Fin g) (Fin g) ℤ) (γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hM : IsUnit (matrixMatrixDef_260 γ₁ τ).det) :
    (P * γ₁.toBlocks₁₁ + Q * γ₁.toBlocks₂₁).map ((↑) : ℤ → ℂ) * τ
        + (P * γ₁.toBlocks₁₂ + Q * γ₁.toBlocks₂₂).map ((↑) : ℤ → ℂ)
      = (P.map (↑) * matrixMatrixDef_150 γ₁ τ + Q.map (↑)) * matrixMatrixDef_260 γ₁ τ := by
  have e : P.map ((↑) : ℤ → ℂ) * matrixMatrixDef_150 γ₁ τ * matrixMatrixDef_260 γ₁ τ
      = P.map (↑) * (γ₁.toBlocks₁₁.map (↑) * τ + γ₁.toBlocks₁₂.map (↑)) := by
    rw [matrixMatrixDef_150, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [Matrix.add_mul, e, matrixMatrixDef_260]
  simp only [core_arithmetic_eq_of_matrix_lem_76, matrix_linear_eq_of_matrix_lem_536, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem core_arithmetic_eq_of_matrix_lem_634 {γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h_mem_hyp_1934 : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel τ) :
    matrixMatrixDef_150 (γ₂ * γ₁) τ = matrixMatrixDef_150 γ₂ (matrixMatrixDef_150 γ₁ τ) := by
  have hM : IsUnit (matrixMatrixDef_260 γ₁ τ).det := (det_ne_zero_of_matrix_lem_46 h_mem_hyp_1934 hτ).isUnit
  have hnum : (γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (γ₂ * γ₁).toBlocks₁₂.map (↑)
      = (γ₂.toBlocks₁₁.map (↑) * matrixMatrixDef_150 γ₁ τ + γ₂.toBlocks₁₂.map (↑)) * matrixMatrixDef_260 γ₁ τ := by
    rw [core_arithmetic_eq_of_matrix_lem_302, core_arithmetic_eq_of_matrix_lem_740]
    exact core_arithmetic_eq_of_matrix_det_lem_32 _ _ γ₁ τ hM
  have hden : matrixMatrixDef_260 (γ₂ * γ₁) τ = matrixMatrixDef_260 γ₂ (matrixMatrixDef_150 γ₁ τ) * matrixMatrixDef_260 γ₁ τ := by
    rw [matrixMatrixDef_260, matrixMatrixDef_260, core_arithmetic_eq_of_matrix_lem_410, core_arithmetic_eq_of_matrix_lem_144]
    exact core_arithmetic_eq_of_matrix_det_lem_32 _ _ γ₁ τ hM
  have e : matrixMatrixDef_150 (γ₂ * γ₁) τ = ((γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ
      + (γ₂ * γ₁).toBlocks₁₂.map (↑)) * (matrixMatrixDef_260 (γ₂ * γ₁) τ)⁻¹ := rfl
  rw [e, hnum, hden, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixMatrixDef_260 γ₁ τ),
    mul_nonsing_inv _ hM, Matrix.one_mul]
  rfl

end Arithmetic2.AbelianHeights
