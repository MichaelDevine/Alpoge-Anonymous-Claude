module
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem MatrixLinearNs2686.zmod_eq_of_matrix_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (MatrixLinearNs2686.matrix_linear_ne_zero_lem_244 matrix_eq_zero_lem_168)
  have hd : J 1 1 = -J 0 0 := by
    have := matrix_eq_zero_lem_168.1
    rw [trace_fin_two] at this
    linear_combination this
  have matrix_linear_eq_lem_8896 := congrFun (congrFun h 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at matrix_linear_eq_lem_8896 h_eq_hyp_6922
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -matrix_linear_eq_lem_8896
  · linear_combination -h_eq_hyp_6922

theorem MatrixLinearNs2686.matrix_linear_eq_zero_lem_322 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (MatrixLinearNs2686.matrix_linear_ne_zero_lem_244 matrix_eq_zero_lem_168)
  have hd : J 1 1 = -J 0 0 := by
    have := matrix_eq_zero_lem_168.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have matrix_linear_eq_lem_8896 := congrFun (congrFun h' 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at matrix_linear_eq_lem_8896 h_eq_hyp_6922
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_eq_hyp_6922
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination matrix_linear_eq_lem_8896 - J 0 0 * ht

end Corollaries.ConvexMeasureNs62
