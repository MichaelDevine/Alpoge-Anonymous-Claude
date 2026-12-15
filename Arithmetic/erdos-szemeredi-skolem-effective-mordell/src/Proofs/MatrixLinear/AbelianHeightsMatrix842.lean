module
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix260
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

def matrixDef_842 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (Matrix.single 0 0 k) 0 1

def matrixDetMatrixDef (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

def matrixDef_656 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - Matrix.single 0 0 1) (-Matrix.single 0 0 1) (Matrix.single 0 0 1) (1 - Matrix.single 0 0 1)


private lemma matrix_eq_lem_1434 {n : ℕ} (a : ℤ) :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) a).map ((↑) : ℤ → ℂ) = Matrix.single 0 0 (a : ℂ) := by
  ext i j
  simp [Matrix.single_apply]

private lemma matrix_eq_lem_2360 {n : ℕ} :
    (Matrix.single (0 : Fin (n + 1)) (0 : Fin (n + 1)) (1 : ℤ)) * Matrix.single 0 0 1 = Matrix.single 0 0 1 := by
  rw [Matrix.single_mul_single_same, mul_one]

theorem matrix_mem_lem_100 (k : ℤ) : matrixDef_842 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixDef_842, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, by simp⟩

theorem matrix_eq_lem_1196 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixMatrixDef_150 (matrixDef_842 g k) τ = τ + Matrix.single 0 0 (k : ℂ) := by
  simp [matrixMatrixDef_150, matrixMatrixDef_260, matrixDef_842, matrix_eq_lem_1434]

private lemma matrix_linear_eq_of_matrix_det_lem_30 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
  apply Matrix.inv_eq_left_inv
  have h : (U * U⁻¹).map (Int.castRingHom ℂ) = 1 := by
    rw [Matrix.mul_nonsing_inv U hU]
    simp
  rw [Matrix.map_mul] at h
  exact h

theorem core_arithmetic_mem_of_matrix_det_lem {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    matrixDetMatrixDef U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixDetMatrixDef, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simpa using Matrix.mul_nonsing_inv U hU

theorem core_arithmetic_eq_of_matrix_det_lem_28 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_150 (matrixDetMatrixDef U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  simp [matrixMatrixDef_150, matrixMatrixDef_260, matrixDetMatrixDef, matrix_linear_eq_of_matrix_det_lem_30 hU, Matrix.transpose_map]

theorem matrix_det_mem_lem_12 : matrixDef_656 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixDef_656, SymplecticGroup.fromBlocks_mem_iff]
  have hE := matrix_eq_lem_2360 (n := g)
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.sub_mul, Matrix.mul_sub, hE]

private lemma matrix_eq_zero_lem_74 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    matrixMatrixDef_260 (matrixDef_656 g) τ = of fun i j => if i = 0 then τ 0 j else (1 : Matrix _ _ ℂ) i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrixMatrixDef_260, matrixDef_656, matrix_eq_lem_1434, Matrix.mul_apply, Matrix.single_apply, Matrix.one_apply,
      Matrix.map_sub]
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrixMatrixDef_260, matrixDef_656, matrix_eq_lem_1434, Matrix.mul_apply, Matrix.one_apply, hi, hi',
      Matrix.map_sub]

private lemma matrix_linear_eq_zero_of_matrix_lem_6 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixDef_656 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (matrixDef_656 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) =
      of fun i j => if i = 0 then (if j = 0 then -1 else 0) else τ i j := by
  ext i j
  by_cases hi : i = 0
  · subst hi
    simp [matrixDef_656, matrix_eq_lem_1434, Matrix.mul_apply, Matrix.single_apply, Matrix.map_sub,
      Matrix.sub_mul, eq_comm]
    split_ifs <;> simp
  · have hi' : ¬(0 : Fin (g + 1)) = i := fun h => hi h.symm
    simp [matrixDef_656, matrix_eq_lem_1434, Matrix.mul_apply, hi, hi', Matrix.map_sub, Matrix.sub_mul]

theorem det_eq_of_matrix_lem_66 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (matrixMatrixDef_260 (matrixDef_656 g) τ).det = τ 0 0 := by
  rw [matrix_eq_zero_lem_74, Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  · intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hji : j < i := hij
    simp [hi, Matrix.one_apply, hji.ne']

theorem core_arithmetic_eq_of_matrix_lem_882 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (hτ : τ 0 0 ≠ 0) :
    matrixMatrixDef_150 (matrixDef_656 g) τ = matrixDetAbsDef τ := by
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixMatrixDef_260 (matrixDef_656 g) τ).det := by
    rw [det_eq_of_matrix_lem_66]
    exact isUnit_iff_ne_zero.2 hτ
  have hmul : matrixDetAbsDef τ * matrixMatrixDef_260 (matrixDef_656 g) τ =
      (matrixDef_656 g).toBlocks₁₁.map ((↑) : ℤ → ℂ) * τ + (matrixDef_656 g).toBlocks₁₂.map ((↑) : ℤ → ℂ) := by
    rw [matrix_eq_zero_lem_74, matrix_linear_eq_zero_of_matrix_lem_6]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i <;>
      simp [matrixDetAbsDef, Matrix.one_apply, Fin.succ_ne_zero, Fin.succ_inj] <;> field_simp <;> ring
  rw [matrixMatrixDef_150, ← hmul, Matrix.mul_nonsing_inv_cancel_right _ _ diff_det_eq_of_matrix_lem_6]

end Arithmetic2.AbelianHeights
