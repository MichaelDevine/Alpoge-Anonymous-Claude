module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixPred14
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart46
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma core_arithmetic_eq_of_matrix_lem_306 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma core_arithmetic_eq_of_matrix_lem_792 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma matrix_linear_eq_of_matrix_lem_536 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
  simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)

private lemma core_arithmetic_eq_of_matrix_lem_344 (P N : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ⬝ᵥ (Pᵀ * N * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ N *ᵥ (P *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem core_arithmetic_eq_lem_5840 : IsMatrixMemPred16 := by
  intro g γ₁ γ₂ h_mem_hyp_1934 h_step_hyp_56032 τ hτ s₁ s₂ hs₁ hs₂ z
  obtain ⟨h_step_hyp_10248, -, hP₂, -⟩ := det_eq_of_matrix_lem_96 matrix_linear_eq_lem_14128 h_step_hyp_56032 hτ
  obtain ⟨h_step_hyp_17350, -, h_step_hyp_28838⟩ := matrix_linear_eq_lem_14128 g γ₂ h_step_hyp_56032 τ hτ
  obtain ⟨h_step_hyp_60460, -, -⟩ := matrix_linear_eq_lem_14128 g γ₁ h_mem_hyp_1934 _ h_step_hyp_10248
  have hact : matrixMatrixDef_20 (γ₁ * γ₂) τ = matrixMatrixDef_20 γ₁ (matrixMatrixDef_20 γ₂ τ) := h_step_hyp_28838 γ₁ h_mem_hyp_1934
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := matrixMatrixDef_20 γ₂ τ with hτ₂
  set Q₂ := matrixMatrixDef_60 γ₂ τ with hQ₂
  set Q₁ := matrixMatrixDef_60 γ₁ τ₂ with hQ₁
  have h_det_hyp_32 : IsUnit Q₂.det := h_step_hyp_17350
  have h_det_hyp_8 : IsUnit Q₁.det := h_step_hyp_60460
  have h_step_hyp_56172 : Q₂⁻¹ᵀ = G₂.toBlocks₁₁ - τ₂ * G₂.toBlocks₂₁ := hP₂
  have mvpoly_poly_coeff_eq_lem_106 : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = G₁ * G₂ := matrix_linear_eq_of_matrix_lem_536 γ₁ γ₂
  have hC : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * G₂.toBlocks₁₁ + G₁.toBlocks₂₂ * G₂.toBlocks₂₁ := by
    rw [mvpoly_poly_coeff_eq_lem_106, core_arithmetic_eq_of_matrix_lem_306]
  have hQ : matrixMatrixDef_60 (γ₁ * γ₂) τ = Q₁ * Q₂ := by
    have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
      rw [hτ₂, matrixMatrixDef_20, Matrix.mul_assoc, nonsing_inv_mul _ h_det_hyp_32, Matrix.mul_one]
    have h_step_hyp_4788 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    have h_step_hyp_58392 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
    have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
        G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
    rw [matrixMatrixDef_60, mvpoly_poly_coeff_eq_lem_106, core_arithmetic_eq_of_matrix_lem_306, core_arithmetic_eq_of_matrix_lem_792, h_step_hyp_4788, h2, h1, h_step_hyp_58392]
    noncomm_ring
  have hP : (matrixMatrixDef_60 (γ₁ * γ₂) τ)⁻¹ᵀ = Q₁⁻¹ᵀ * Q₂⁻¹ᵀ := by
    rw [hQ, Matrix.mul_inv_rev, transpose_mul]
  have h_le_hyp_1434 : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * Q₂⁻¹ᵀ + Q₁ * G₂.toBlocks₂₁ := by
    have h_step_hyp_4788 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    rw [hC, h_step_hyp_56172, h_step_hyp_4788]
    noncomm_ring
  have hQP : Q₁ᵀ * Q₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ h_det_hyp_8, transpose_one]
  have hN : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixMatrixDef_60 (γ₁ * γ₂) τ)⁻¹ᵀ =
      (Q₂⁻¹ᵀ)ᵀ * (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) * Q₂⁻¹ᵀ + G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ := by
    rw [h_le_hyp_1434, hP, transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (G₂.toBlocks₂₁ᵀ), ← Matrix.mul_assoc Q₁ᵀ, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hq : z ⬝ᵥ (((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
      (matrixMatrixDef_60 (γ₁ * γ₂) τ)⁻¹ᵀ) *ᵥ z =
      (Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z) +
        z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z := by
    rw [hN, add_mulVec, dotProduct_add, core_arithmetic_eq_of_matrix_lem_344]
  have e1 : sumMatrixDef_6 (matrixMatrixDef_20 γ₁ τ₂) 0 0 (Q₁⁻¹ᵀ *ᵥ (Q₂⁻¹ᵀ *ᵥ z)) *
      exp (-(Real.pi * I * ((Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z)))) =
        s₁ * sumMatrixDef_6 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) := hs₁ (Q₂⁻¹ᵀ *ᵥ z)
  have e2 : sumMatrixDef_6 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) *
      exp (-(Real.pi * I * (z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z))) =
        s₂ * sumMatrixDef_6 τ 0 0 z := hs₂ z
  rw [hq, hact, hP, ← mulVec_mulVec, mul_add, neg_add, Complex.exp_add, ← mul_assoc, e1,
    mul_assoc, e2, mul_assoc]

end Arithmetic2.AbelianHeights

