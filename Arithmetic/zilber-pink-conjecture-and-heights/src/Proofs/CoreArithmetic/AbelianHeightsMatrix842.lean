module

public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix260
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178
public import Mathlib.LinearAlgebra.Matrix.Block
public import Proofs.CoreArithmetic.CoreArithmeticNs822MatrixEq992

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix

variable {g : ℕ}

def matrixDef_842 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (MatrixLinearNs1754.CoreArithmeticNs822.matrix_lt_lem_124 g k).choose

theorem matrix_mem_lem_100 (k : ℤ) : matrixDef_842 g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (MatrixLinearNs1754.CoreArithmeticNs822.matrix_lt_lem_124 g k).choose_spec.1

theorem matrix_eq_lem_1196 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixMatrixDef_150 (matrixDef_842 g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (MatrixLinearNs1754.CoreArithmeticNs822.matrix_lt_lem_124 g k).choose_spec.2 τ

open Classical in
def matrixDetMatrixDef (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (MatrixLinearNs1754.CoreArithmeticNs822.core_arithmetic_eq_lem_21198 g U h).choose else 1

theorem core_arithmetic_mem_of_matrix_det_lem {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    matrixDetMatrixDef U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixDetMatrixDef, dif_pos hU]
  exact (MatrixLinearNs1754.CoreArithmeticNs822.core_arithmetic_eq_lem_21198 g U hU).choose_spec.1

theorem core_arithmetic_eq_of_matrix_det_lem_28 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_150 (matrixDetMatrixDef U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [matrixDetMatrixDef, dif_pos hU]
  exact (MatrixLinearNs1754.CoreArithmeticNs822.core_arithmetic_eq_lem_21198 g U hU).choose_spec.2 τ

def matrixDef_656 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (MatrixLinearNs1754.CoreArithmeticNs822.det_eq_lem_326 g).choose

theorem matrix_det_mem_lem_12 : matrixDef_656 g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (MatrixLinearNs1754.CoreArithmeticNs822.det_eq_lem_326 g).choose_spec.1

theorem det_eq_of_matrix_lem_66 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixMatrixDef_260 (matrixDef_656 g) τ).det = τ 0 0 :=
  ((MatrixLinearNs1754.CoreArithmeticNs822.det_eq_lem_326 g).choose_spec.2 τ).1

theorem core_arithmetic_eq_of_matrix_lem_882 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixMatrixDef_150 (matrixDef_656 g) τ = matrixDetAbsDef τ :=
  ((MatrixLinearNs1754.CoreArithmeticNs822.det_eq_lem_326 g).choose_spec.2 τ).2 h

end Arithmetic2.AbelianHeights
