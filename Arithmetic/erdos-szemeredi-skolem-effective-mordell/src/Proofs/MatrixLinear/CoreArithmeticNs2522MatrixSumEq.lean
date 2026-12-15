import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixEq1102
import Proofs.MatrixLinear.CoreArithmeticNs2522SumEq1796

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

variable {g : ℕ}

private theorem matrix_sum_eq_lem_118 {ν : Type} [Fintype ν] [DecidableEq ν] (U : GL ν ℤ) (Y : Matrix ν ν ℝ) (i j : ν) :
    matrixMatrixDef_124 U Y i j = ∑ a, ∑ b, (U : Matrix ν ν ℤ) a i * Y a b * (U : Matrix ν ν ℤ) b j := by
  rw [Finset.sum_comm]
  simp [matrixMatrixDef_124, mul_apply, Finset.sum_mul]

private def matrixDetMatrixDef_10 (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin (g + 1)) (Fin (g + 1)) ℤ :=
  of (Fin.cons (Fin.cons 1 r) fun i => Fin.cons 0 (W i))

private theorem det_eq_of_matrix_lem_160 (r : Fin g → ℤ) (W : Matrix (Fin g) (Fin g) ℤ) : (matrixDetMatrixDef_10 r W).det = W.det := by
  have e : (matrixDetMatrixDef_10 r W).submatrix Fin.succ Fin.succ = W := by
    ext i j
    simp [matrixDetMatrixDef_10]
  rw [det_succ_column_zero, Fin.sum_univ_succ, Fin.succAbove_zero, e]
  simp [matrixDetMatrixDef_10]

theorem convex_measure_prop_lem_20 {Y : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (h : Y.IsSymm) (h0 : 0 < Y 0 0) (W : GL (Fin g) ℤ) :
    ∃ U : GL (Fin (g + 1)) ℤ, matrixMatrixDef_124 U Y 0 0 = Y 0 0 ∧ (∀ i : Fin g, |matrixMatrixDef_124 U Y 0 i.succ| ≤ Y 0 0 / 2) ∧
      matrixMatrixDef_112 (matrixMatrixDef_124 U Y) = matrixMatrixDef_124 W (matrixMatrixDef_112 Y) := by
  set c : Fin g → ℝ := fun j => ∑ k, Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j with hc
  set r : Fin g → ℤ := fun j => -round (c j / Y 0 0) with hr
  have diff_det_eq_of_matrix_lem_6 : IsUnit (matrixDetMatrixDef_10 r (W : Matrix (Fin g) (Fin g) ℤ)) := by
    rw [isUnit_iff_isUnit_det, det_eq_of_matrix_lem_160, ← isUnit_iff_isUnit_det]
    exact W.isUnit
  obtain ⟨U, hU⟩ := diff_det_eq_of_matrix_lem_6
  have hs : ∀ k : Fin g, Y k.succ 0 = Y 0 k.succ := fun k => h.apply _ _
  have e0 : matrixMatrixDef_124 U Y 0 0 = Y 0 0 := by
    simp [matrix_sum_eq_lem_118, hU, matrixDetMatrixDef_10, Fin.sum_univ_succ]
  have e1 : ∀ j : Fin g, matrixMatrixDef_124 U Y 0 j.succ = Y 0 0 * r j + c j := fun j => by
    simp [matrix_sum_eq_lem_118, hU, matrixDetMatrixDef_10, Fin.sum_univ_succ, hc]
  have e2 : ∀ i j : Fin g, matrixMatrixDef_124 U Y i.succ j.succ = r i * (Y 0 0 * r j + c j) + c i * r j +
      ∑ a, ∑ b, (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ * (W : Matrix (Fin g) (Fin g) ℤ) b j := by
    intro i j
    have a1 : ∑ k, r i * Y 0 k.succ * (W : Matrix (Fin g) (Fin g) ℤ) k j = r i * c j := by
      simp only [hc, Finset.mul_sum, mul_assoc]
    have a2 : ∑ k, (W : Matrix (Fin g) (Fin g) ℤ) k i * Y 0 k.succ * r j = c i * r j := by
      simp only [hc, Finset.sum_mul, mul_comm (Y _ _)]
    simp only [matrix_sum_eq_lem_118, hU, matrixDetMatrixDef_10, Fin.sum_univ_succ, of_apply, Fin.cons_zero, Fin.cons_succ, hs,
      Finset.sum_add_distrib, a1, a2]
    ring
  refine ⟨U, e0, fun i => ?_, ?_⟩
  · have : Y 0 0 * r i + c i = Y 0 0 * (c i / Y 0 0 - round (c i / Y 0 0)) := by
      simp only [hr, Int.cast_neg]
      field_simp
      ring
    rw [e1, this, abs_mul, abs_of_pos h0, div_eq_mul_one_div (Y 0 0) 2]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) h0.le
  · ext i j
    have matrix_linear_eq_lem_9940 : matrixMatrixDef_124 W (matrixMatrixDef_112 Y) i j = ∑ a, ∑ b, (W : Matrix (Fin g) (Fin g) ℤ) a i * Y a.succ b.succ *
        (W : Matrix (Fin g) (Fin g) ℤ) b j - c i * c j / Y 0 0 := by
      simp only [matrix_sum_eq_lem_118, matrixMatrixDef_112, of_apply, hc, Finset.sum_mul_sum, Finset.sum_div,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [matrix_linear_eq_lem_9940, matrixMatrixDef_112, of_apply, e0, e1, e1, e2]
    field_simp
    ring

theorem matrix_linear_prop_of_matrix_lem_246 {Y : Matrix (Fin g) (Fin g) ℝ} (h : Y.PosDef) :
    ∃ U : GL (Fin g) ℤ, MatrixLinearNs2778 (matrixMatrixDef_124 U Y) := by
  induction g with
  | zero => exact ⟨1, fun i => i.elim0, fun x => by simp⟩
  | succ g ih =>
    obtain ⟨U, hU⟩ := matrix_linear_le_lem_2122 h 0
    have hp := matrix_eq_lem_2222 h U
    have h0 : 0 < matrixMatrixDef_124 U Y 0 0 := hp.diag_pos
    obtain ⟨W, hW⟩ := ih (matrix_linear_eq_lem_9264 hp)
    obtain ⟨T, e0, e1, e2⟩ := convex_measure_prop_lem_20 (isHermitian_iff_isSymm.1 hp.isHermitian) h0 W
    have hT := matrix_eq_lem_2222 hp T
    refine ⟨U * T, ?_⟩
    rw [matrix_eq_lem_1102]
    refine MatrixLinearNs2778.matrix_linear_prop_of_abs_lem_2 (isHermitian_iff_isSymm.1 hT.isHermitian) hT.diag_pos (fun i => ?_)
      (fun i => e0 ▸ e1 i) (e2 ▸ hW)
    rw [e0, ← matrix_eq_lem_1102]
    exact hU _ i

end CoreArithmeticNs2522
