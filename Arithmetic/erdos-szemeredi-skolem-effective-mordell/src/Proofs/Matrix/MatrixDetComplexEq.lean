module
public import Proofs.Matrix.MatrixDetRingHom10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma aux_eq_lem_6163 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X * Y).map ((↑) : ℤ → ℂ) = X.map (↑) * Y.map (↑) := by
  ext i j
  simp [Matrix.mul_apply]

private lemma eq_of_matrix_lem_85 (X Y : Matrix (Fin g) (Fin g) ℤ) :
    (X + Y).map ((↑) : ℤ → ℂ) = X.map (↑) + Y.map (↑) :=
  Matrix.map_add _ Int.cast_add X Y

private lemma eq_of_matrix_lem_302 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₁ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_lem_787 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₁₂ = γ₂.toBlocks₁₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₁₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_lem_409 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₁ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₁ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₁ := by
  ext i j
  simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_lem_134 (γ₂ γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₂ * γ₁).toBlocks₂₂ = γ₂.toBlocks₂₁ * γ₁.toBlocks₁₂ + γ₂.toBlocks₂₂ * γ₁.toBlocks₂₂ := by
  ext i j
  simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma complex_eq_of_matrix_det_lem_8 (P Q : Matrix (Fin g) (Fin g) ℤ) (γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hM : IsUnit (matrixComplexDef_177 γ₁ τ).det) :
    (P * γ₁.toBlocks₁₁ + Q * γ₁.toBlocks₂₁).map ((↑) : ℤ → ℂ) * τ
        + (P * γ₁.toBlocks₁₂ + Q * γ₁.toBlocks₂₂).map ((↑) : ℤ → ℂ)
      = (P.map (↑) * matrixComplexDef_92 γ₁ τ + Q.map (↑)) * matrixComplexDef_177 γ₁ τ := by
  have e : P.map ((↑) : ℤ → ℂ) * matrixComplexDef_92 γ₁ τ * matrixComplexDef_177 γ₁ τ
      = P.map (↑) * (γ₁.toBlocks₁₁.map (↑) * τ + γ₁.toBlocks₁₂.map (↑)) := by
    rw [matrixComplexDef_92, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hM, Matrix.mul_one]
  rw [Matrix.add_mul, e, matrixComplexDef_177]
  simp only [eq_of_matrix_lem_85, aux_eq_lem_6163, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  abel

theorem eq_of_matrix_complex_lem_216 {γ₁ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (h_step_24658 : γ₁ ∈ symplecticGroup (Fin g) ℤ)
    (γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : AuxNs1421 τ) :
    matrixComplexDef_92 (γ₂ * γ₁) τ = matrixComplexDef_92 γ₂ (matrixComplexDef_92 γ₁ τ) := by
  have hM : IsUnit (matrixComplexDef_177 γ₁ τ).det := (det_ne_zero_of_matrix_complex_lem_5 h_step_24658 hτ).isUnit
  have hnum : (γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (γ₂ * γ₁).toBlocks₁₂.map (↑)
      = (γ₂.toBlocks₁₁.map (↑) * matrixComplexDef_92 γ₁ τ + γ₂.toBlocks₁₂.map (↑)) * matrixComplexDef_177 γ₁ τ := by
    rw [eq_of_matrix_lem_302, eq_of_matrix_lem_787]
    exact complex_eq_of_matrix_det_lem_8 _ _ γ₁ τ hM
  have hden : matrixComplexDef_177 (γ₂ * γ₁) τ = matrixComplexDef_177 γ₂ (matrixComplexDef_92 γ₁ τ) * matrixComplexDef_177 γ₁ τ := by
    rw [matrixComplexDef_177, matrixComplexDef_177, eq_of_matrix_lem_409, eq_of_matrix_lem_134]
    exact complex_eq_of_matrix_det_lem_8 _ _ γ₁ τ hM
  have e : matrixComplexDef_92 (γ₂ * γ₁) τ = ((γ₂ * γ₁).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ
      + (γ₂ * γ₁).toBlocks₁₂.map (↑)) * (matrixComplexDef_177 (γ₂ * γ₁) τ)⁻¹ := rfl
  rw [e, hnum, hden, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixComplexDef_177 γ₁ τ),
    mul_nonsing_inv _ hM, Matrix.one_mul]
  rfl

end aux_sym_5167.aux_sym_6953
