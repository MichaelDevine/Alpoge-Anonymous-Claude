module
public import Proofs.Matrix.MatrixDetComplex35
public import Proofs.Matrix.MatrixDetComplexEq24
public import Proofs.Matrix.MatrixDetComplexEq19

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma eq_of_matrix_complex_lem_100 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₁ = M.toBlocks₂₁ * N.toBlocks₁₁ + M.toBlocks₂₂ * N.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma eq_of_matrix_complex_lem_270 (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₁ * N.toBlocks₁₂ + M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma aux_eq_lem_6163 (γ₁ γ₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = γ₁.map (Int.cast : ℤ → ℂ) * γ₂.map (Int.cast : ℤ → ℂ) := by
  simpa using Matrix.map_mul (f := Int.castRingHom ℂ) (L := γ₁) (M := γ₂)

private lemma eq_of_matrix_complex_lem_111 (P N : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    z ⬝ᵥ (Pᵀ * N * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ N *ᵥ (P *ᵥ z) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem aux_lem_7549 : matrixComplexDef_195 := by
  intro g γ₁ γ₂ h_step_24658 h_step_49616 τ hτ s₁ s₂ hs₁ hs₂ z
  obtain ⟨h_step_9023, -, hP₂, -⟩ := det_eq_of_matrix_complex_lem_8 aux_lem_33507 h_step_49616 hτ
  obtain ⟨h_step_15317, -, h_step_25479⟩ := aux_lem_33507 g γ₂ h_step_49616 τ hτ
  obtain ⟨h_step_53509, -, -⟩ := aux_lem_33507 g γ₁ h_step_24658 _ h_step_9023
  have hact : matrixComplexDef_3 (γ₁ * γ₂) τ = matrixComplexDef_3 γ₁ (matrixComplexDef_3 γ₂ τ) := h_step_25479 γ₁ h_step_24658
  set G₁ := γ₁.map (Int.cast : ℤ → ℂ) with hG₁
  set G₂ := γ₂.map (Int.cast : ℤ → ℂ) with hG₂
  set τ₂ := matrixComplexDef_3 γ₂ τ with hτ₂
  set Q₂ := matrixComplexDef_27 γ₂ τ with hQ₂
  set Q₁ := matrixComplexDef_27 γ₁ τ₂ with hQ₁
  have h_step_14610 : IsUnit Q₂.det := h_step_15317
  have h_step_5107 : IsUnit Q₁.det := h_step_53509
  have h_step_49733 : Q₂⁻¹ᵀ = G₂.toBlocks₁₁ - τ₂ * G₂.toBlocks₂₁ := hP₂
  have aux_sym_5060 : (γ₁ * γ₂).map (Int.cast : ℤ → ℂ) = G₁ * G₂ := aux_eq_lem_6163 γ₁ γ₂
  have hC : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * G₂.toBlocks₁₁ + G₁.toBlocks₂₂ * G₂.toBlocks₂₁ := by
    rw [aux_sym_5060, eq_of_matrix_complex_lem_100]
  have hQ : matrixComplexDef_27 (γ₁ * γ₂) τ = Q₁ * Q₂ := by
    have h1 : τ₂ * Q₂ = G₂.toBlocks₁₁ * τ + G₂.toBlocks₁₂ := by
      rw [hτ₂, matrixComplexDef_3, Matrix.mul_assoc, nonsing_inv_mul _ h_step_14610, Matrix.mul_one]
    have h_step_4199 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    have h_step_51679 : Q₂ = G₂.toBlocks₂₁ * τ + G₂.toBlocks₂₂ := rfl
    have h2 : (G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂) * Q₂ =
        G₁.toBlocks₂₁ * (τ₂ * Q₂) + G₁.toBlocks₂₂ * Q₂ := by noncomm_ring
    rw [matrixComplexDef_27, aux_sym_5060, eq_of_matrix_complex_lem_100, eq_of_matrix_complex_lem_270, h_step_4199, h2, h1, h_step_51679]
    noncomm_ring
  have hP : (matrixComplexDef_27 (γ₁ * γ₂) τ)⁻¹ᵀ = Q₁⁻¹ᵀ * Q₂⁻¹ᵀ := by
    rw [hQ, Matrix.mul_inv_rev, transpose_mul]
  have h_step_5293 : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ =
      G₁.toBlocks₂₁ * Q₂⁻¹ᵀ + Q₁ * G₂.toBlocks₂₁ := by
    have h_step_4199 : Q₁ = G₁.toBlocks₂₁ * τ₂ + G₁.toBlocks₂₂ := rfl
    rw [hC, h_step_49733, h_step_4199]
    noncomm_ring
  have hQP : Q₁ᵀ * Q₁⁻¹ᵀ = 1 := by
    rw [← transpose_mul, nonsing_inv_mul _ h_step_5107, transpose_one]
  have hN : ((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * (matrixComplexDef_27 (γ₁ * γ₂) τ)⁻¹ᵀ =
      (Q₂⁻¹ᵀ)ᵀ * (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) * Q₂⁻¹ᵀ + G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ := by
    rw [h_step_5293, hP, transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc,
      Matrix.mul_assoc (G₂.toBlocks₂₁ᵀ), ← Matrix.mul_assoc Q₁ᵀ, hQP, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  have hq : z ⬝ᵥ (((γ₁ * γ₂).map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ *
      (matrixComplexDef_27 (γ₁ * γ₂) τ)⁻¹ᵀ) *ᵥ z =
      (Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z) +
        z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z := by
    rw [hN, add_mulVec, dotProduct_add, eq_of_matrix_complex_lem_111]
  have e1 : matrixComplexExpDef_12 (matrixComplexDef_3 γ₁ τ₂) 0 0 (Q₁⁻¹ᵀ *ᵥ (Q₂⁻¹ᵀ *ᵥ z)) *
      exp (-(Real.pi * I * ((Q₂⁻¹ᵀ *ᵥ z) ⬝ᵥ (G₁.toBlocks₂₁ᵀ * Q₁⁻¹ᵀ) *ᵥ (Q₂⁻¹ᵀ *ᵥ z)))) =
        s₁ * matrixComplexExpDef_12 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) := hs₁ (Q₂⁻¹ᵀ *ᵥ z)
  have e2 : matrixComplexExpDef_12 τ₂ 0 0 (Q₂⁻¹ᵀ *ᵥ z) *
      exp (-(Real.pi * I * (z ⬝ᵥ (G₂.toBlocks₂₁ᵀ * Q₂⁻¹ᵀ) *ᵥ z))) =
        s₂ * matrixComplexExpDef_12 τ 0 0 z := hs₂ z
  rw [hq, hact, hP, ← mulVec_mulVec, mul_add, neg_add, Complex.exp_add, ← mul_assoc, e1,
    mul_assoc, e2, mul_assoc]

end aux_sym_5167.aux_sym_6953

