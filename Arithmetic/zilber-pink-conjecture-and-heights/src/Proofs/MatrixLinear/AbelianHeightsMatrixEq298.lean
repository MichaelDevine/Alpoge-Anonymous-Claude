module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetZmod

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private lemma matrix_eq_lem_298 (B : Matrix (Fin g) (Fin g) ℤ) :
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

private lemma matrix_linear_eq_of_matrix_lem_364 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_60 (fromBlocks 1 (2 • B) 0 1) τ = 1 := by
  rw [matrixMatrixDef_60, matrix_eq_lem_298, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, zero_mul,
    zero_add]

private lemma matrix_linear_eq_of_matrix_lem_686 (B : Matrix (Fin g) (Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_20 (fromBlocks 1 (2 • B) 0 1) τ = τ + 2 • B.map (Int.cast : ℤ → ℂ) := by
  rw [matrixMatrixDef_20, matrix_linear_eq_of_matrix_lem_364, matrix_eq_lem_298]
  simp

private lemma matrix_linear_eq_of_matrix_lem_858 (B : Matrix (Fin g) (Fin g) ℤ) (n : Fin g → ℤ) :
    matrixDef_858 n ⬝ᵥ B.map (Int.cast : ℤ → ℂ) *ᵥ matrixDef_858 n = ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
  simp only [matrixDef_858, dotProduct, mulVec, map_apply]
  push_cast
  rfl

private lemma matrix_linear_eq_of_matrix_lem_1182 (B : Matrix (Fin g) (Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    sumMatrixDef_6 (τ + 2 • B.map (Int.cast : ℤ → ℂ)) 0 0 z = sumMatrixDef_6 τ 0 0 z := by
  unfold sumMatrixDef_6
  refine tsum_congr fun n => ?_
  simp only [add_zero]
  have hsplit : matrixDef_858 n ⬝ᵥ (τ + 2 • B.map (Int.cast : ℤ → ℂ)) *ᵥ matrixDef_858 n =
      matrixDef_858 n ⬝ᵥ τ *ᵥ matrixDef_858 n + 2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ) := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
      matrix_linear_eq_of_matrix_lem_858, nsmul_eq_mul]
    push_cast
    ring
  have matrix_linear_le_lem_796 : exp (Real.pi * I * (2 * ((n ⬝ᵥ B *ᵥ n : ℤ) : ℂ))) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n ⬝ᵥ B *ᵥ n, by ring⟩
  rw [hsplit, mul_add, add_right_comm, Complex.exp_add _ (Real.pi * I * _), matrix_linear_le_lem_796, mul_one]

private lemma matrix_eq_lem_2674 : Siegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨(isSymm_one).smul I, ?_⟩
  have : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [this]
  exact PosDef.one

theorem matrix_linear_eq_lem_9216 : IsMatrixDetExistsPred26 := by
  intro g B _
  refine ⟨I • 1, matrix_eq_lem_2674, 1, ?_, ?_⟩
  · intro z
    rw [matrix_linear_eq_of_matrix_lem_686, matrix_linear_eq_of_matrix_lem_364, matrix_eq_lem_298, matrix_linear_eq_of_matrix_lem_1182]
    simp
  · rw [matrix_linear_eq_of_matrix_lem_364]
    simp

end Arithmetic2.AbelianHeights

