module
public import Proofs.MvPolynomial.MvpolyMatrixDet32

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

private lemma of_matrix_lem_174 {g : ℕ} {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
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
  obtain ⟨h_step_11541, h12, h21, h_step_11716⟩ := fromBlocks_inj.1 h
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero] at h_step_11541 h12 h21 h_step_11716
  have h_step_19138 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₁ = γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_step_46467 : (γ.map (Int.castRingHom ℂ)).toBlocks₁₂ = γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := rfl
  have aux_sym_2964 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₁ = γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) := rfl
  have h_step_45669 : (γ.map (Int.castRingHom ℂ)).toBlocks₂₂ = γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := rfl
  simp only [h_step_19138, h_step_46467, aux_sym_2964, h_step_45669] at h_step_11541 h12 h21 h_step_11716
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h_step_11541]
    noncomm_ring
  · rw [← sub_eq_zero, ← neg_eq_zero, ← h_step_11716]
    noncomm_ring
  · have h_step_38535 := congrArg Neg.neg h12
    rw [neg_neg] at h_step_38535
    rw [← h_step_38535]
    noncomm_ring
  · rw [← h21]
    noncomm_ring

private lemma eq_of_matrix_complex_lem_160 {g : ℕ} {A B C D : Matrix (Fin g) (Fin g) ℂ}
    (hAC : Aᵀ * C = Cᵀ * A) (hBD : Bᵀ * D = Dᵀ * B) (hAD : Aᵀ * D - Cᵀ * B = 1)
    (hDA : Dᵀ * A - Bᵀ * C = 1) (W Z : Matrix (Fin g) (Fin g) ℂ) :
    (A * W + B)ᵀ * (C * Z + D) - (C * W + D)ᵀ * (A * Z + B) = Wᵀ - Z := by
  simp only [transpose_add, transpose_mul]
  calc _ = Wᵀ * (Aᵀ * C - Cᵀ * A) * Z + Wᵀ * (Aᵀ * D - Cᵀ * B) - (Dᵀ * A - Bᵀ * C) * Z +
        (Bᵀ * D - Dᵀ * B) := by noncomm_ring
    _ = Wᵀ - Z := by rw [hAC, hBD, hAD, hDA]; noncomm_ring

private lemma complex_eq_of_matrix_lem_7 {g : ℕ} (Y : Matrix (Fin g) (Fin g) ℂ) :
    Y - Y.map (starRingEnd ℂ) = (2 * I) • (Y.map Complex.im).map Complex.ofRealHom := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofRealHom_eq_coe, Complex.sub_conj]
  push_cast
  ring

private lemma complex_of_matrix_lem_57 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_19 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [matrixComplexDef_19, Matrix.mul_apply, map_sum]

private lemma complex_of_matrix_lem_33 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    (matrixComplexDef_17 γ τ).map (starRingEnd ℂ) =
      γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ.map (starRingEnd ℂ) +
        γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ) := by
  ext i j
  simp [matrixComplexDef_17, Matrix.mul_apply, map_sum]

theorem aux_lem_7353 : matrixDetComplexDef_76 := by
  intro g γ hγ τ hτ
  obtain ⟨hAC, hBD, hAD, hDA⟩ := of_matrix_lem_174 hγ
  by_cases aux_sym_6395 : (matrixComplexDef_19 γ τ).det = 0
  · rcases isEmpty_or_nonempty (Fin g) with hg | hg
    · rw [det_isEmpty] at aux_sym_6395
      exact absurd aux_sym_6395 one_ne_zero
    · have hinv : (matrixComplexDef_19 γ τ)⁻¹ = 0 :=
        nonsing_inv_apply_not_isUnit _ (by rw [isUnit_iff_ne_zero, not_not]; exact aux_sym_6395)
      rw [matrixComplexDef_22, hinv, Matrix.mul_zero, aux_sym_6395]
      simp
  · have hu : IsUnit (matrixComplexDef_19 γ τ).det := isUnit_iff_ne_zero.2 aux_sym_6395
    have h_step_52148 : τᵀ = τ := hτ.1
    have h_step_34711 : (τ.map (starRingEnd ℂ))ᵀ = τ.map (starRingEnd ℂ) := by
      rw [← transpose_map, h_step_52148]
    have h1 := eq_of_matrix_complex_lem_160 hAC hBD hAD hDA (τ.map (starRingEnd ℂ)) τ
    have h2 := eq_of_matrix_complex_lem_160 hAC hBD hAD hDA (τ.map (starRingEnd ℂ))
      (τ.map (starRingEnd ℂ))
    rw [h_step_34711, sub_self, sub_eq_zero, ← complex_of_matrix_lem_33, ← complex_of_matrix_lem_57] at h2
    rw [h_step_34711, ← complex_of_matrix_lem_33, ← matrixComplexDef_19, ← matrixComplexDef_17,
      ← complex_of_matrix_lem_57] at h1
    have h_step_49219 : ((matrixComplexDef_19 γ τ).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (matrixComplexDef_19 γ τ).det :=
      (RingHom.map_det (starRingEnd ℂ) _).symm
    have aux_sym_1520 : IsUnit ((matrixComplexDef_19 γ τ).map (starRingEnd ℂ)).det := by
      rw [h_step_49219, isUnit_iff_ne_zero, map_ne_zero]
      exact aux_sym_6395
    have h_step_30511 : matrixComplexDef_22 γ τ * matrixComplexDef_19 γ τ = matrixComplexDef_17 γ τ :=
      nonsing_inv_mul_cancel_right _ _ hu
    have h_step_42629 : (matrixComplexDef_22 γ τ).map (starRingEnd ℂ) =
        (matrixComplexDef_17 γ τ).map (starRingEnd ℂ) *
          ((matrixComplexDef_19 γ τ).map (starRingEnd ℂ))⁻¹ := by
      rw [← h_step_30511, Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ aux_sym_1520]
    have key : ((matrixComplexDef_19 γ τ).map (starRingEnd ℂ))ᵀ *
        (matrixComplexDef_22 γ τ - (matrixComplexDef_22 γ τ).map (starRingEnd ℂ)) *
          matrixComplexDef_19 γ τ = τ - τ.map (starRingEnd ℂ) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ (matrixComplexDef_22 γ τ), h_step_30511, h_step_42629,
        ← Matrix.mul_assoc, ← h2, mul_nonsing_inv_cancel_right _ _ aux_sym_1520, ← neg_sub, h1, neg_sub]
    have hd := congrArg Matrix.det key
    have h_step_38824 : ∀ Y : Matrix (Fin g) (Fin g) ℝ,
        (Y.map Complex.ofRealHom).det = ((Y.det : ℝ) : ℂ) := fun Y => (RingHom.map_det _ Y).symm
    rw [det_mul, det_mul, det_transpose, complex_eq_of_matrix_lem_7, complex_eq_of_matrix_lem_7, det_smul, det_smul, h_step_49219,
      h_step_38824, h_step_38824] at hd
    have h_step_17376 : (2 * I) ^ Fintype.card (Fin g) ≠ 0 := pow_ne_zero _ (by simp)
    have h3 : ((‖(matrixComplexDef_19 γ τ).det‖ ^ 2 *
        ((matrixComplexDef_22 γ τ).map Complex.im).det : ℝ) : ℂ) = ((τ.map Complex.im).det : ℝ) := by
      apply mul_left_cancel₀ h_step_17376
      rw [← hd]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have hn : ‖(matrixComplexDef_19 γ τ).det‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 aux_sym_6395)
    rw [eq_div_iff hn, ← Complex.ofReal_injective h3]
    ring
