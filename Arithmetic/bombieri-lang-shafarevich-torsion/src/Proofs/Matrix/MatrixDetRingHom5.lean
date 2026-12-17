module
public import Proofs.Matrix.MatrixDetSubmonoid

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private abbrev matrixComplexDef_197 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g) (Fin g) ℂ :=
  U.map (Int.cast : ℤ → ℂ)

private lemma eq_of_matrix_det_lem_27 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixComplexDef_197 U * matrixComplexDef_197 U⁻¹ = 1 := by
  have h := congrArg (fun M => M.map (Int.castRingHom ℂ)) (mul_nonsing_inv U hU)
  simp only [Matrix.map_mul] at h
  simpa using h

private def matrixDetDef_35 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    (Fin g → ℤ) ≃ (Fin g → ℤ) where
  toFun n := Uᵀ *ᵥ n
  invFun n := U⁻¹ᵀ *ᵥ n
  left_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, mul_nonsing_inv U hU, transpose_one, one_mulVec]
  right_inv n := by
    simp only [mulVec_mulVec, ← transpose_mul, nonsing_inv_mul U hU, transpose_one, one_mulVec]

private lemma eq_of_matrix_lem_239 (U : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complexDef_594 (Uᵀ *ᵥ n) = (matrixComplexDef_197 U)ᵀ *ᵥ complexDef_594 n := by
  ext j
  have h := RingHom.map_mulVec (Int.castRingHom ℂ) Uᵀ n j
  exact h

private lemma of_matrix_det_lem_39 (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    matrixComplexExpDef_12 (matrixComplexDef_197 U * τ * (matrixComplexDef_197 U)ᵀ) 0 0 (matrixComplexDef_197 U *ᵥ z) =
      matrixComplexExpDef_12 τ 0 0 z := by
  have key : ∀ v w : Fin g → ℂ,
      v ⬝ᵥ matrixComplexDef_197 U *ᵥ w = ((matrixComplexDef_197 U)ᵀ *ᵥ v) ⬝ᵥ w := by
    intro v w
    rw [dotProduct_mulVec, mulVec_transpose]
  unfold matrixComplexExpDef_12
  simp only [add_zero]
  rw [← (matrixDetDef_35 U hU).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * (complexDef_594 m ⬝ᵥ τ *ᵥ complexDef_594 m) +
      2 * Real.pi * I * (complexDef_594 m ⬝ᵥ z)))]
  congr 1
  ext n
  simp only [matrixDetDef_35, Equiv.coe_fn_mk, eq_of_matrix_lem_239]
  rw [← mulVec_mulVec, ← mulVec_mulVec, key, key]

theorem aux_lem_7801 : matrixDetComplexDef_45 := by
  intro g U hU _
  have hinv := eq_of_matrix_det_lem_27 U hU
  have aux_sym_5060 : (fromBlocks U 0 0 U⁻¹ᵀ).map (Int.cast : ℤ → ℂ) =
      fromBlocks (matrixComplexDef_197 U) 0 0 (matrixComplexDef_197 U⁻¹)ᵀ := by
    rw [fromBlocks_map]
    simp [matrixComplexDef_197, Matrix.transpose_map]
  have hdenom : ∀ τ : Matrix (Fin g) (Fin g) ℂ,
      matrixComplexDef_27 (fromBlocks U 0 0 U⁻¹ᵀ) τ = (matrixComplexDef_197 U⁻¹)ᵀ := by
    intro τ
    simp [matrixComplexDef_27, aux_sym_5060]
  have h_step_11127 : ((matrixComplexDef_197 U⁻¹)ᵀ)⁻¹ = (matrixComplexDef_197 U)ᵀ := by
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
    have h_step_14739 : matrixComplexDef_3 (fromBlocks U 0 0 U⁻¹ᵀ) ((I : ℂ) • 1) =
        matrixComplexDef_197 U * ((I : ℂ) • 1) * (matrixComplexDef_197 U)ᵀ := by
      simp only [matrixComplexDef_3, aux_sym_5060, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
        add_zero]
      rw [hdenom, h_step_11127]
    rw [h_step_14739, hdenom, h_step_11127, transpose_transpose, aux_sym_5060, toBlocks_fromBlocks₂₁,
      of_matrix_det_lem_39 U hU]
    simp
  · rw [hdenom, det_transpose, one_pow]
    have h := congrArg Matrix.det hinv
    rw [det_mul, det_one] at h
    simpa [matrixComplexDef_197, Int.cast_det] using h.symm

end aux_sym_5167.aux_sym_6953

