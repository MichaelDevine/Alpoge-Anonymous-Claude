module
public import Proofs.Matrix.MatrixFinsetSum8
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace aux_sym_5167.AuxStruct51

open Matrix

variable {g : ℕ}

def matrixDef_58 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (vecCons (vecCons 1 s) fun i => vecCons 0 (W i))

@[simp] private theorem eq_of_matrix_lem_45 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    matrixDef_58 s W 0 0 = 1 := by simp [matrixDef_58]

@[simp] private theorem eq_of_matrix_lem_296 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (j : Fin g) :
    matrixDef_58 s W 0 j.succ = s j := by simp [matrixDef_58]

@[simp] private theorem eq_zero_of_matrix_lem_55 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (i : Fin g) :
    matrixDef_58 s W i.succ 0 = 0 := by simp [matrixDef_58]

@[simp] private theorem eq_of_matrix_lem_445 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) (i j : Fin g) :
    matrixDef_58 s W i.succ j.succ = W i j := by simp [matrixDef_58]

theorem det_eq_of_matrix_lem_36 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) :
    (matrixDef_58 s W).det = W.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp only [eq_zero_of_matrix_lem_55, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    eq_of_matrix_lem_45, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
  congr 1

private theorem eq_of_matrix_lem_252 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) : matrixDef_81 (matrixDef_58 s W) Y 0 0 = Y 0 0 := by
  simp [matrixDef_81, mul_apply, Fin.sum_univ_succ]

private theorem sum_eq_of_matrix_lem_60 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (j : Fin g) :
    matrixDef_81 (matrixDef_58 s W) Y 0 j.succ = Y 0 0 * s j + ∑ i, Y 0 i.succ * W i j := by
  simp [matrixDef_81, mul_apply, Fin.sum_univ_succ]

private theorem sum_eq_of_matrix_lem_58 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (i : Fin g) :
    matrixDef_81 (matrixDef_58 s W) Y i.succ 0 = s i * Y 0 0 + ∑ k, (W k i : ℝ) * Y k.succ 0 := by
  simp [matrixDef_81, mul_apply, Fin.sum_univ_succ]

private theorem sum_eq_of_matrix_lem_59 (s : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ)
    (Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (i j : Fin g) :
    matrixDef_81 (matrixDef_58 s W) Y i.succ j.succ = (s i * Y 0 0 + ∑ k, (W k i : ℝ) * Y k.succ 0) * s j +
      ∑ m, (s i * Y 0 m.succ + ∑ k, (W k i : ℝ) * Y k.succ m.succ) * W m j := by
  simp [matrixDef_81, mul_apply, Fin.sum_univ_succ]

private theorem sum_of_matrix_lem_5 {y a b : ℝ} (hy : y ≠ 0) (r u v : Fin g → ℝ) (T : Matrix (Fin g) (Fin g) ℝ) :
    (a * y + ∑ k, u k * r k) * b + ∑ m, (a * r m + ∑ k, u k * T k m) * v m -
        (a * y + ∑ k, u k * r k) * (y * b + ∑ m, r m * v m) / y =
      ∑ m, (∑ k, u k * (T k m - r k * r m / y)) * v m := by
  have h1 : ∑ m, (a * r m + ∑ k, u k * T k m) * v m =
      a * ∑ m, r m * v m + ∑ m, (∑ k, u k * T k m) * v m := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have aux_sym_7472 : ∀ m, ∑ k, u k * (T k m - r k * r m / y) = ∑ k, u k * T k m - (∑ k, u k * r k) * r m / y :=
    fun m => by
      rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ m, (∑ k, u k * (T k m - r k * r m / y)) * v m =
      ∑ m, (∑ k, u k * T k m) * v m - (∑ k, u k * r k) * (∑ m, r m * v m) / y := by
    simp only [aux_sym_7472]
    calc ∑ m, ((∑ k, u k * T k m) - (∑ k, u k * r k) * r m / y) * v m
        = ∑ m, ((∑ k, u k * T k m) * v m - (∑ k, u k * r k) / y * (r m * v m)) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ m, (∑ k, u k * T k m) * v m - (∑ k, u k * r k) / y * ∑ m, r m * v m := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
      _ = _ := by ring
  rw [h1, h2]
  field_simp
  ring

theorem matrix_det_eq_zero_lem_11 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hY : Y.IsSymm) (h0 : 0 < Y 0 0)
    (W : Matrix (Fin g) (Fin g) ℤ) (hW : IsUnit W.det) :
    ∃ V : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ, IsUnit V.det ∧ (∀ i, V i 0 = if i = 0 then 1 else 0) ∧
      matrixDef_81 V Y 0 0 = Y 0 0 ∧ (∀ j : Fin g, |matrixDef_81 V Y 0 j.succ| ≤ Y 0 0 / 2) ∧
        matrix_aux (matrixDef_81 V Y) = matrixDef_81 W (matrix_aux Y) := by
  have hr : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => hY.apply 0 k.succ
  refine ⟨matrixDef_58 (fun j => -round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)) W, ?_, ?_,
    eq_of_matrix_lem_252 _ _ _, fun j => ?_, ?_⟩
  · rw [det_eq_of_matrix_lem_36]
    exact hW
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · rw [sum_eq_of_matrix_lem_60]
    have h := abs_sub_round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)
    have he : Y 0 0 * ((-round ((∑ i, Y 0 i.succ * W i j) / Y 0 0) : ℤ) : ℝ) + ∑ i, Y 0 i.succ * W i j =
        Y 0 0 * ((∑ i, Y 0 i.succ * W i j) / Y 0 0 - round ((∑ i, Y 0 i.succ * W i j) / Y 0 0)) := by
      push_cast
      field_simp
      ring
    rw [he, abs_mul, abs_of_pos h0]
    nlinarith
  · ext i j
    simp only [matrix_aux, of_apply, sum_eq_of_matrix_lem_59, sum_eq_of_matrix_lem_58,
      sum_eq_of_matrix_lem_60, eq_of_matrix_lem_252, hr]
    refine (sum_of_matrix_lem_5 h0.ne' (fun k => Y 0 k.succ) (fun k => (W k i : ℝ)) (fun m => (W m j : ℝ))
      (of fun k m => Y k.succ m.succ)).trans ?_
    simp [matrixDef_81, mul_apply]

end aux_sym_5167.AuxStruct51
