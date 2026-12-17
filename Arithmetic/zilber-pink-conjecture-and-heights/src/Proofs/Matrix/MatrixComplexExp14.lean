module
public import Proofs.Matrix.MatrixDetSubmonoid

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

private lemma matrix_complex_lem_3 (B : Matrix (Fin g) (Fin g) ℤ) :
    (fromBlocks 1 (2 • B) 0 1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map
        (Int.cast : ℤ → ℂ) =
      fromBlocks 1 (2 • B.map (Int.cast : ℤ → ℂ)) 0 1 := by
  rw [fromBlocks_map]
  congr 1
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one
  · ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, nsmul_eq_mul,
      nsmul_eq_mul]
    push_cast
    rfl
  · exact (Matrix.map_zero _ Int.cast_zero).trans rfl
  · exact Matrix.map_one _ Int.cast_zero Int.cast_one

private lemma eq_of_matrix_complex_lem_76 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_27 (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [matrixComplexDef_27, matrix_complex_lem_3, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma complex_eq_of_matrix_lem_52 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_3 (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [matrixComplexDef_3, eq_of_matrix_complex_lem_76, matrix_complex_lem_3]
  simp

private lemma complex_eq_of_matrix_lem_61 (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    complexDef_594 n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ complexDef_594 n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [complexDef_594, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma complex_eq_of_matrix_lem_77 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    matrixComplexExpDef_12 (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = matrixComplexExpDef_12 τ 0 0 z := by
  unfold matrixComplexExpDef_12
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : complexDef_594 n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ complexDef_594 n =
      complexDef_594 n ⬝ᵥ τ *ᵥ complexDef_594 n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      complex_eq_of_matrix_lem_61, nsmul_eq_mul]
    push_cast
    ring
  have aux_sym_3753 : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), aux_sym_3753, mul_one]

private lemma matrix_complex_lem_41 : AuxNs1421 (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem aux_lem_21735 : matrixDetComplexDef_29 := by
  intro g B _
  refine ⟨I • 1, matrix_complex_lem_41, 1, ?_, ?_⟩
  · intro z
    rw [complex_eq_of_matrix_lem_52, eq_of_matrix_complex_lem_76, matrix_complex_lem_3, complex_eq_of_matrix_lem_77]
    simp
  · rw [eq_of_matrix_complex_lem_76]
    simp

end aux_sym_5167.aux_sym_6953

