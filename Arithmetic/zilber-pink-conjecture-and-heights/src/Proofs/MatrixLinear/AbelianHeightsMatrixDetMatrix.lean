module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private abbrev matrixDetMatrixDef_22 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma matrix_linear_eq_of_matrix_det_lem_40 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixDetMatrixDef_22 U * matrixDetMatrixDef_22 U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def matrixDetDef_82 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma matrix_linear_eq_of_matrix_lem_392 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    matrixDef_858 (Uᵀ *ᵥ n) = (matrixDetMatrixDef_22 U)ᵀ *ᵥ matrixDef_858 n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma matrix_linear_eq_of_matrix_det_lem_104 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    sumMatrixDef_6 (matrixDetMatrixDef_22 U * τ * (matrixDetMatrixDef_22 U)ᵀ) 0 0 (matrixDetMatrixDef_22 U *ᵥ z) =
      sumMatrixDef_6 τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ matrixDetMatrixDef_22 U *ᵥ w = ((matrixDetMatrixDef_22 U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold sumMatrixDef_6
  simp only [add_zero]
  rw [← (matrixDetDef_82 U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (matrixDef_858 m ⬝ᵥ τ *ᵥ matrixDef_858 m) +
      2 * Real.pi * I * (matrixDef_858 m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [matrixDetDef_82, Equiv.coe_fn_mk, matrix_linear_eq_of_matrix_lem_392]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem matrix_linear_eq_lem_3270 : IsMatrixDetExistsPred44 := by
  intro g U hU _
  have hinv := matrix_linear_eq_of_matrix_det_lem_40 U hU
  have mvpoly_poly_coeff_eq_lem_106 : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (matrixDetMatrixDef_22 U) 0 0 (matrixDetMatrixDef_22 U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [matrixDetMatrixDef_22, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      matrixMatrixDef_60 (fromBlocks U 0 0 U⁻¹ᵀ) τ = (matrixDetMatrixDef_22 U⁻¹)ᵀ := by
    intro τ
    simp [matrixMatrixDef_60, mvpoly_poly_coeff_eq_lem_106]
  have h_eq_hyp_1976 : ((matrixDetMatrixDef_22 U⁻¹)ᵀ)⁻¹ = (matrixDetMatrixDef_22 U)ᵀ := by
    apply inv_eq_right_inv
    rw [← transpose_mul, hinv, transpose_one]
  refine ⟨(I : ℂ) • 1, ⟨?_, ?_⟩, 1, ?_, ?_⟩
  · simp [Matrix.IsSymm]
  · have : ((I : ℂ) • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [this]
    exact PosDef.one
  · intro z
    have h_step_hyp_16732 : matrixMatrixDef_20 (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        matrixDetMatrixDef_22 U * ((I : ℂ) • 1) * (matrixDetMatrixDef_22 U)ᵀ := by
      simp only [matrixMatrixDef_20, mvpoly_poly_coeff_eq_lem_106, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, h_eq_hyp_1976]
    rw [h_step_hyp_16732, hdenom, h_eq_hyp_1976, transpose_transpose, mvpoly_poly_coeff_eq_lem_106, toBlocks_fromBlocks₂₁,
      matrix_linear_eq_of_matrix_det_lem_104 U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [matrixDetMatrixDef_22, Int.cast_det] using h.symm

end Arithmetic2.AbelianHeights

