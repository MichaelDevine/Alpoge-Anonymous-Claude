module
public import Proofs.Matrix.MatrixDetZmodEq10

@[expose] public section

namespace AuxNs3019.AuxNs273

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem AuxNs6298.zmod_eq_of_matrix_lem_2 (aux_sym_5952 : AuxNs6298 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (AuxNs6298.aux_ne_zero_lem_275 aux_sym_5952)
  have hd : J 1 1 = -J 0 0 := by
    have := aux_sym_5952.1
    rw [trace_fin_two] at this
    linear_combination this
  have aux_sym_6981 := congrFun (congrFun h 0) 0
  have h_step_39727 := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at aux_sym_6981 h_step_39727
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -aux_sym_6981
  · linear_combination -h_step_39727

theorem AuxNs6298.trace_eq_zero_lem_4 (aux_sym_5952 : AuxNs6298 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (AuxNs6298.aux_ne_zero_lem_275 aux_sym_5952)
  have hd : J 1 1 = -J 0 0 := by
    have := aux_sym_5952.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have aux_sym_6981 := congrFun (congrFun h' 0) 0
  have h_step_39727 := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at aux_sym_6981 h_step_39727
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_step_39727
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination aux_sym_6981 - J 0 0 * ht

end AuxNs3019.AuxNs273
