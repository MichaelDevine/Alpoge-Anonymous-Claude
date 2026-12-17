module

public import Proofs.Matrix.MatrixDetRingHom10
public import Proofs.Matrix.MatrixComplex12
public import Mathlib.LinearAlgebra.Matrix.Block
public import Proofs.Matrix.MatrixDetComplexEq10

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

variable {g : ℕ}

def matrixDef_323 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (AuxNs4386.AuxNs1531.aux_lem_26174 g k).choose

theorem aux_mem_lem_984 (k : ℤ) : matrixDef_323 g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (AuxNs4386.AuxNs1531.aux_lem_26174 g k).choose_spec.1

theorem matrix_complex_eq_lem_22 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixComplexDef_92 (matrixDef_323 g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (AuxNs4386.AuxNs1531.aux_lem_26174 g k).choose_spec.2 τ

open Classical in
def matrixDef_100 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (AuxNs4386.AuxNs1531.aux_lem_27382 g U h).choose else 1

theorem mem_of_matrix_det_lem_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    matrixDef_100 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixDef_100, dif_pos hU]
  exact (AuxNs4386.AuxNs1531.aux_lem_27382 g U hU).choose_spec.1

theorem complex_eq_of_matrix_det_lem_6 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_92 (matrixDef_100 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [matrixDef_100, dif_pos hU]
  exact (AuxNs4386.AuxNs1531.aux_lem_27382 g U hU).choose_spec.2 τ

def matrixDef_251 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (AuxNs4386.AuxNs1531.aux_lem_28431 g).choose

theorem aux_mem_lem_713 : matrixDef_251 g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (AuxNs4386.AuxNs1531.aux_lem_28431 g).choose_spec.1

theorem det_eq_of_matrix_complex_lem_4 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixComplexDef_177 (matrixDef_251 g) τ).det = τ 0 0 :=
  ((AuxNs4386.AuxNs1531.aux_lem_28431 g).choose_spec.2 τ).1

theorem eq_of_matrix_complex_lem_295 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    matrixComplexDef_92 (matrixDef_251 g) τ = matrixComplexDef_99 τ :=
  ((AuxNs4386.AuxNs1531.aux_lem_28431 g).choose_spec.2 τ).2 h

end aux_sym_5167.aux_sym_6953
