module
public import Proofs.Matrix.MatrixComplexDeriv15

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

private lemma matrix_complex_lem_20 (g : ℕ) :
    (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).map (Int.cast : ℤ → ℂ) =
      fromBlocks 1 0 0 1 := by
  rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.fromBlocks_one]

theorem aux_lem_9224 : matrixComplexDef_70 := by
  intro g τ
  rw [matrixComplexDef_3, matrixComplexDef_27, matrix_complex_lem_20, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

end aux_sym_5167.aux_sym_6953

