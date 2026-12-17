module

public import Proofs.Matrix.MatrixDetComplex57

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace AuxNs4386.AuxNs1531

open Matrix

theorem matrix_complex_eq_lem_18 {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_complex_eq_zero_lem_14 {n : Type*} :
    (0 : Matrix n n ℤ).map ((↑) : ℤ → ℂ) = 0 :=
  Matrix.map_zero _ Int.cast_zero

theorem complex_eq_of_matrix_lem_93 {n : Type*} (M N : Matrix n n ℤ) :
    (M - N).map ((↑) : ℤ → ℂ) = M.map (↑) - N.map (↑) :=
  Matrix.map_sub _ Int.cast_sub M N

theorem complex_eq_of_matrix_lem_99 {n : Type*} (M : Matrix n n ℤ) :
    (-M).map ((↑) : ℤ → ℂ) = -M.map (↑) :=
  Matrix.map_neg _ Int.cast_neg M

theorem complex_eq_of_matrix_lem_101 {n : Type*} [Fintype n] (M N : Matrix n n ℤ) :
    (M * N).map ((↑) : ℤ → ℂ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Int.castRingHom ℂ)

def matrixDef_36 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks 1 (single 0 0 k) 0 1

theorem aux_mem_lem_34 (g : ℕ) (k : ℤ) :
    matrixDef_36 g k ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  rw [matrixDef_36, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, ?_, by simp⟩
  simp [transpose_single]

theorem aux_lem_26174 : auxDef_13974 := by
  intro g k
  refine ⟨matrixDef_36 g k, aux_mem_lem_34 g k, fun τ => ?_⟩
  simp only [aux_sym_47, aux_decl_84, matrixDef_36, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, matrix_complex_eq_lem_18, matrix_complex_eq_zero_lem_14,
    zero_mul, zero_add, one_mul, inv_one, mul_one]
  congr 1
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [single_apply, h]

def matrixDef_134 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  fromBlocks Uᵀ 0 0 U⁻¹

theorem mem_of_matrix_det_lem_13 {g : ℕ} (U : Matrix (Fin g) (Fin g) ℤ) (hU : IsUnit U.det) :
    matrixDef_134 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [matrixDef_134, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  simp [mul_nonsing_inv U hU]

theorem aux_lem_27382 : auxDef_149 := by
  intro g U hU
  refine ⟨matrixDef_134 U, mem_of_matrix_det_lem_13 U hU, fun τ => ?_⟩
  have hinv : (U⁻¹.map ((↑) : ℤ → ℂ))⁻¹ = U.map ((↑) : ℤ → ℂ) := by
    apply inv_eq_left_inv
    rw [← complex_eq_of_matrix_lem_101, mul_nonsing_inv U hU, matrix_complex_eq_lem_18]
  simp only [aux_sym_47, aux_decl_84, matrixDef_134, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, matrix_complex_eq_zero_lem_14, zero_mul, zero_add, add_zero, hinv,
    transpose_map]

def matrixDef_210 (g : ℕ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ := single 0 0 1

theorem aux_eq_lem_6801 (g : ℕ) : (matrixDef_210 g)ᵀ = matrixDef_210 g := by
  simp [matrixDef_210, transpose_single]

theorem aux_eq_lem_6945 (g : ℕ) : matrixDef_210 g * matrixDef_210 g = matrixDef_210 g := by
  simp [matrixDef_210]

def matrixDef_200 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  fromBlocks (1 - matrixDef_210 g) (-matrixDef_210 g) (matrixDef_210 g) (1 - matrixDef_210 g)

theorem aux_mem_lem_256 (g : ℕ) : matrixDef_200 g ∈ symplecticGroup (Fin (g + 1)) ℤ := by
  have hE := aux_eq_lem_6945 g
  rw [matrixDef_200, SymplecticGroup.fromBlocks_mem_iff]
  simp only [transpose_sub, transpose_one, transpose_neg, aux_eq_lem_6801]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mul_sub, sub_mul, mul_neg, neg_mul, one_mul, mul_one, hE] <;> abel

def matrixComplexDef_179 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  of fun i j => if i = 0 then τ 0 j else (1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j

theorem complex_eq_lem_48 (g : ℕ) : (matrixDef_210 g).map ((↑) : ℤ → ℂ) = single 0 0 1 := by
  ext i j
  by_cases h : (0 = i ∧ 0 = j) <;> simp [matrixDef_210, single_apply, h]

theorem eq_of_matrix_complex_lem_239 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    aux_decl_84 (matrixDef_200 g) τ = matrixComplexDef_179 τ := by
  have h1 : (1 - matrixDef_210 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [complex_eq_of_matrix_lem_93, matrix_complex_eq_lem_18, complex_eq_lem_48]
  rw [aux_decl_84, matrixDef_200, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, complex_eq_lem_48, h1]
  ext i j
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = 0
    · subst hj
      simp [matrixComplexDef_179]
    · simp [matrixComplexDef_179, hj, one_apply_ne' hj, single_apply, Ne.symm hj]
  · simp [matrixComplexDef_179, hi, single_mul_apply_of_ne (h := hi), single_apply, Ne.symm hi]

theorem det_eq_of_matrix_complex_lem_27 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) : (matrixComplexDef_179 τ).det = τ 0 0 := by
  have hU : (matrixComplexDef_179 τ).IsUpperTriangular := by
    intro i j hij
    have hi : i ≠ 0 := by
      rintro rfl
      exact absurd hij (Fin.not_lt_zero j)
    have hij' : i ≠ j := fun h => (lt_irrefl j) (h ▸ hij)
    simp [matrixComplexDef_179, hi, one_apply_ne hij']
  rw [det_of_isUpperTriangular hU, Fin.prod_univ_succ]
  simp [matrixComplexDef_179, Fin.succ_ne_zero]

theorem matrix_complex_eq_zero_lem_3 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (i j : Fin (g + 1)) :
    ((1 - single 0 0 1 : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) * τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) i j =
      if i = 0 then 0 else τ i j := by
  rw [sub_mul, one_mul, Matrix.sub_apply]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, single_mul_apply_of_ne (h := hi)]

theorem complex_of_matrix_lem_42 {g : ℕ} (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) (h : τ 0 0 ≠ 0) :
    auxDef_123 τ * matrixComplexDef_179 τ =
      (1 - matrixDef_210 g).map ((↑) : ℤ → ℂ) * τ + (-matrixDef_210 g).map ((↑) : ℤ → ℂ) := by
  have h1 : (1 - matrixDef_210 g).map ((↑) : ℤ → ℂ) = 1 - single 0 0 1 := by
    rw [complex_eq_of_matrix_lem_93, matrix_complex_eq_lem_18, complex_eq_lem_48]
  have h2 : (-matrixDef_210 g).map ((↑) : ℤ → ℂ) = -single 0 0 1 := by
    rw [complex_eq_of_matrix_lem_99, complex_eq_lem_48]
  rw [h1, h2]
  ext i j
  rw [Matrix.add_apply, matrix_complex_eq_zero_lem_3, mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simp [auxDef_123, matrixComplexDef_179, Fin.succ_ne_zero]
    field_simp
  · simp [auxDef_123, matrixComplexDef_179, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm]
    field_simp
    ring
  · simp [auxDef_123, matrixComplexDef_179, Fin.succ_ne_zero, sub_mul, single_apply, (Fin.succ_ne_zero i').symm]
    field_simp
  · simp [auxDef_123, matrixComplexDef_179, Fin.succ_ne_zero, one_apply, sub_mul, single_apply, (Fin.succ_ne_zero j').symm, (Fin.succ_ne_zero i').symm]
    field_simp
    ring

theorem aux_lem_28431 : matrixDetComplexDef := by
  intro g
  refine ⟨matrixDef_200 g, aux_mem_lem_256 g, fun τ => ⟨?_, fun h => ?_⟩⟩
  · rw [eq_of_matrix_complex_lem_239, det_eq_of_matrix_complex_lem_27]
  · have aux_sym_6395 : IsUnit (matrixComplexDef_179 τ).det := by
      rw [det_eq_of_matrix_complex_lem_27]
      exact Ne.isUnit h
    rw [aux_sym_47, eq_of_matrix_complex_lem_239, matrixDef_200, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
      ← complex_of_matrix_lem_42 τ h]
    exact mul_nonsing_inv_cancel_right _ _ aux_sym_6395

end AuxNs4386.AuxNs1531
