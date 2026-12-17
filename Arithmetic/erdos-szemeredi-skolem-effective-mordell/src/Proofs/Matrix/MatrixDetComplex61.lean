module
public import Proofs.Matrix.MatrixDetRingHom10
public import Proofs.Matrix.MatrixComplex12
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

def matrixDef_323 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def matrixDef_100 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def matrixDef_251 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma matrix_complex_eq_lem_26 {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma matrix_eq_lem_271 {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem aux_mem_lem_984 (k : ℤ) : matrixDef_323 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixDef_323, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem matrix_complex_eq_lem_22 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixComplexDef_92 (matrixDef_323 g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [matrixComplexDef_92, matrixComplexDef_177, matrixDef_323, matrix_complex_eq_lem_26]

private lemma complex_eq_of_matrix_det_lem_5 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem mem_of_matrix_det_lem_2 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    matrixDef_100 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixDef_100, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem complex_eq_of_matrix_det_lem_6 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_92 (matrixDef_100 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [matrixComplexDef_92, matrixComplexDef_177, matrixDef_100, complex_eq_of_matrix_det_lem_5 hU, Matrix.transpose_map]

theorem aux_mem_lem_713 : matrixDef_251 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixDef_251, SymplecticGroup.fromBlocks_mem_iff]
  have hE := matrix_eq_lem_271 (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma matrix_complex_eq_zero_lem_4 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixComplexDef_177 (matrixDef_251 g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrixComplexDef_177, matrixDef_251, matrix_complex_eq_lem_26, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrixComplexDef_177, matrixDef_251, matrix_complex_eq_lem_26, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma complex_eq_zero_of_matrix_lem (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixDef_251 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (matrixDef_251 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrixDef_251, matrix_complex_eq_lem_26, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrixDef_251, matrix_complex_eq_lem_26, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem det_eq_of_matrix_complex_lem_4 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixComplexDef_177 (matrixDef_251 g) τ).det = τ 0 0 := by
  rw [matrix_complex_eq_zero_lem_4, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem eq_of_matrix_complex_lem_295 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    matrixComplexDef_92 (matrixDef_251 g) τ = matrixComplexDef_99 τ := by
  have aux_sym_6395 : IsUnit (matrixComplexDef_177 (matrixDef_251 g) τ).det := by
    rw [det_eq_of_matrix_complex_lem_4]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : matrixComplexDef_99 τ * matrixComplexDef_177 (matrixDef_251 g) τ =
      (matrixDef_251 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (matrixDef_251 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [matrix_complex_eq_zero_lem_4, complex_eq_zero_of_matrix_lem]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [matrixComplexDef_99, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [matrixComplexDef_92, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ aux_sym_6395]

end aux_sym_5167.aux_sym_6953
