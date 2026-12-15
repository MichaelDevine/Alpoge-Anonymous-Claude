module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred232

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

private lemma matrix_eq_lem_1478 (g : ℕ) :
    (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks 1 0 0 1 := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.fromBlocks_one]

theorem core_arithmetic_eq_lem_7184 : IsMatrixEqPred32 := by
  intro g τ
  rw [matrixMatrixDef_20, matrixMatrixDef_60, matrix_eq_lem_1478, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

end Arithmetic2.AbelianHeights

