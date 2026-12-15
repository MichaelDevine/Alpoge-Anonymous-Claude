module

public import Proofs.MatrixLinear.CoreArithmeticNs822Congr

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MatrixLinearNs1754.CoreArithmeticNs822

open Matrix

theorem matrix_eq_lem_992 {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_eq_zero_lem_268 {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem core_arithmetic_eq_of_matrix_lem_838 {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem core_arithmetic_eq_of_matrix_lem_874 {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem core_arithmetic_eq_of_matrix_lem_876 {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def matrixDef_100 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem core_arithmetic_mem_lem_38 (g : ℕ) (k : ℤ) :
    matrixDef_100 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixDef_100, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem matrix_lt_lem_124 : IsMvpolyPolyEqPred136 := by
  intro g k
  refine ⟨matrixDef_100 g k, core_arithmetic_mem_lem_38 g k, fun τ => ?_⟩
  simp only [arithmeticAction, mvpolyPolyDerivDef, matrixDef_100, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, matrix_eq_lem_992, matrix_eq_zero_lem_268,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def matrixMatrixDef_118 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem core_arithmetic_mem_of_matrix_det_lem_2 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixMatrixDef_118 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixMatrixDef_118, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem core_arithmetic_eq_lem_21198 : IsWittSubspaceExistsPred4 := by
  intro g U hU
  refine ⟨matrixMatrixDef_118 U, core_arithmetic_mem_of_matrix_det_lem_2 U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← core_arithmetic_eq_of_matrix_lem_876, mul_nonsing_inv U hU, matrix_eq_lem_992]
  simp only [arithmeticAction, mvpolyPolyDerivDef, matrixMatrixDef_118, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, matrix_eq_zero_lem_268, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def matrixDef_552 (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem core_arithmetic_eq_lem_10580 (g : ℕ) : (matrixDef_552 g)ᵀ = matrixDef_552 g := by
  simp [matrixDef_552, transpose_single]

theorem matrix_eq_lem_1294 (g : ℕ) : matrixDef_552 g * matrixDef_552 g = matrixDef_552 g := by
  simp [matrixDef_552]

def matrixDef_526 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - matrixDef_552 g) (-matrixDef_552 g) (matrixDef_552 g) (1 - matrixDef_552 g)

theorem core_arithmetic_mem_lem_144 (g : ℕ) : matrixDef_526 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := matrix_eq_lem_1294 g
  rw [matrixDef_526, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, core_arithmetic_eq_lem_10580]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def matrixMatrixDef_270 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem matrix_lt_lem_12 (g : ℕ) : (matrixDef_552 g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [matrixDef_552, single_apply, h]

theorem core_arithmetic_eq_of_matrix_lem_680 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    mvpolyPolyDerivDef (matrixDef_526 g) τ = matrixMatrixDef_270 τ := by
  have h1 : (1 - matrixDef_552 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [core_arithmetic_eq_of_matrix_lem_838, matrix_eq_lem_992, matrix_lt_lem_12]
  rw [mvpolyPolyDerivDef, matrixDef_526, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, matrix_lt_lem_12, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [matrixMatrixDef_270]
    · simp [matrixMatrixDef_270, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [matrixMatrixDef_270, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem det_eq_of_matrix_lem_258 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (matrixMatrixDef_270 τ).det = τ 0 0 := by
  have hU : (matrixMatrixDef_270 τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [matrixMatrixDef_270, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [matrixMatrixDef_270, Fin.succ_ne_zero]

theorem matrix_eq_zero_lem_62 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem core_arithmetic_eq_of_matrix_lem_456 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    matrixMatrixDef_6 τ * matrixMatrixDef_270 τ =
      (1 - matrixDef_552 g).map ((↑) : ℤ → ℂ) * τ + (-matrixDef_552 g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - matrixDef_552 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [core_arithmetic_eq_of_matrix_lem_838, matrix_eq_lem_992, matrix_lt_lem_12]
  have h2 : (-matrixDef_552 g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [core_arithmetic_eq_of_matrix_lem_874, matrix_lt_lem_12]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, matrix_eq_zero_lem_62, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [matrixMatrixDef_6, matrixMatrixDef_270, Fin.succ_ne_zero]
    field_simp
  · simp [matrixMatrixDef_6, matrixMatrixDef_270, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [matrixMatrixDef_6, matrixMatrixDef_270, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [matrixMatrixDef_6, matrixMatrixDef_270, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem det_eq_lem_326 : IsMatrixDetExistsPred := by
  intro g
  refine ⟨matrixDef_526 g, core_arithmetic_mem_lem_144 g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [core_arithmetic_eq_of_matrix_lem_680, det_eq_of_matrix_lem_258]
  · have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixMatrixDef_270 τ).det := by
      rw [det_eq_of_matrix_lem_258]
      exact Ne.isUnit h
    rw [arithmeticAction, core_arithmetic_eq_of_matrix_lem_680, matrixDef_526, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← core_arithmetic_eq_of_matrix_lem_456 τ h]
    exact mul_nonsing_inv_cancel_right _ _ diff_det_eq_of_matrix_lem_6

end MatrixLinearNs1754.CoreArithmeticNs822
