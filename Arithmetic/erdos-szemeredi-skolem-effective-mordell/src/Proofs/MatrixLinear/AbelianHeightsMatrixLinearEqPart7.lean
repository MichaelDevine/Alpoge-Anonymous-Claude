module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

private lemma matrix_linear_eq_of_matrix_lem_616 {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) =
        (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) ∧
      (γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) = 1 ∧
      (γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) -
        (γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ))ᵀ * γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) = 1 := by
  have h := congrArg (Matrix.map · (Int.castRingHom ℂ)) (SymplecticGroup.mem_iff'.1 hγ)
  simp only [Matrix.map_mul, transpose_map, Matrix.map_J] at h
  rw [← fromBlocks_toBlocks (γ.map (Int.castRingHom ℂ)), Matrix.J, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply] at h
  obtain ⟨h_step_hyp_13094, h12, h21, h_step_hyp_13280⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at h_step_hyp_13094 h12 h21 h_step_hyp_13280
  have h_eq_hyp_3380 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_eq_hyp_8098 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have artin_galois_ne_zero_lem_184 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_step_hyp_51572 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [h_eq_hyp_3380, h_eq_hyp_8098, artin_galois_ne_zero_lem_184, h_step_hyp_51572] at h_step_hyp_13094 h12 h21 h_step_hyp_13280
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h_step_hyp_13094]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h_step_hyp_13280]
    noncomm_ring
  · have h_eq_hyp_6714 := congrArg Neg.neg h12
    rw [neg_neg] at h_eq_hyp_6714
    rw [← h_eq_hyp_6714]
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma matrix_linear_eq_of_matrix_lem_740 {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma matrix_linear_eq_of_matrix_lem_94 {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma matrix_linear_eq_of_matrix_lem_1040 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_46 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [matrixMatrixDef_46, Matrix.mul_apply, map_sum]

private lemma matrix_linear_eq_of_matrix_lem_628 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixMatrixDef_42 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [matrixMatrixDef_42, Matrix.mul_apply, map_sum]

theorem matrix_linear_eq_lem_3052 : IsMatrixDetNormMemPred := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := matrix_linear_eq_of_matrix_lem_616 hγ
  by_cases diff_det_eq_of_matrix_lem_6 : (matrixMatrixDef_46 γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at diff_det_eq_of_matrix_lem_6
      exact absurd diff_det_eq_of_matrix_lem_6 one_ne_zero
    · have hinv : (matrixMatrixDef_46 γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact diff_det_eq_of_matrix_lem_6)
      rw [matrixMatrixDef_50, hinv, Matrix.mul_zero, diff_det_eq_of_matrix_lem_6]
      simp
  · have hu : IsUnit (matrixMatrixDef_46 γ τ).det := isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6
    have h_mem_hyp_4058 : τᵀ = τ := hτ.1
    have h_eq_hyp_6044 : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, h_mem_hyp_4058]
    have h1 := matrix_linear_eq_of_matrix_lem_740 hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := matrix_linear_eq_of_matrix_lem_740 hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [h_eq_hyp_6044, sub_self, sub_eq_zero, ← matrix_linear_eq_of_matrix_lem_628, ← matrix_linear_eq_of_matrix_lem_1040] at h2
    rw [h_eq_hyp_6044, ← matrix_linear_eq_of_matrix_lem_628, ← matrixMatrixDef_46, ← matrixMatrixDef_42,
      ← matrix_linear_eq_of_matrix_lem_1040] at h1
    have h_det_abs_le_hyp : ((matrixMatrixDef_46 γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (matrixMatrixDef_46 γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have combinatoricsGraphDef_132 : IsUnit ((matrixMatrixDef_46 γ τ).map (starRingEnd ℂ)).det := by
      rw [h_det_abs_le_hyp, isUnit_iff_ne_zero, map_ne_zero]
      exact diff_det_eq_of_matrix_lem_6
    have h_step_hyp_34626 : matrixMatrixDef_50 γ τ * matrixMatrixDef_46 γ τ = matrixMatrixDef_42 γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have h_le_hyp_11880 : (matrixMatrixDef_50 γ τ).map (starRingEnd ℂ) =
        (matrixMatrixDef_42 γ τ).map (starRingEnd ℂ) *
          ((matrixMatrixDef_46 γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← h_step_hyp_34626, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ combinatoricsGraphDef_132]
    have key : ((matrixMatrixDef_46 γ τ).map (starRingEnd ℂ))ᵀ *
        (matrixMatrixDef_50 γ τ - (matrixMatrixDef_50 γ τ).map (starRingEnd ℂ)) *
          matrixMatrixDef_46 γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (matrixMatrixDef_50 γ τ), h_step_hyp_34626, h_le_hyp_11880,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ combinatoricsGraphDef_132, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have h_eq_hyp_6764 : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, matrix_linear_eq_of_matrix_lem_94, matrix_linear_eq_of_matrix_lem_94, det_smul, det_smul, h_det_abs_le_hyp,
      h_eq_hyp_6764, h_eq_hyp_6764] at hd
    have h_card_ne_zero_hyp_2 : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(matrixMatrixDef_46 γ τ).det‖ ^ 2 *
        ((matrixMatrixDef_50 γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ h_card_ne_zero_hyp_2
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(matrixMatrixDef_46 γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 diff_det_eq_of_matrix_lem_6)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
