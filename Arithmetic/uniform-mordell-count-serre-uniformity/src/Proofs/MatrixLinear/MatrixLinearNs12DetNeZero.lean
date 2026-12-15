module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix

theorem det_ne_zero_of_matrix_zmod_lem_4 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using matrix_eq_zero_lem_168.2 0, fun h0 => matrix_eq_zero_lem_168.2 (J 0 0) ?_⟩
  have h_step_hyp_13094 : J 1 1 = -J 0 0 := by
    have h := matrix_eq_zero_lem_168.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, h_step_hyp_13094]
  ring

theorem matrix_linear_eq_lem_2828 (h : IsMatrixDetPrimeNeZeroPred6) : IsMatrixPrimeCardNeZeroPred := by
  intro p _ K _ ψ J s V Z ν c hψ hp matrix_eq_zero_lem_168 hs coeff_ne_zero_of_val_lem hg hV h_step_hyp_50826 hν h_mem_hyp_1398 IsConvexMeasureExistsPred82 hc
  obtain ⟨diff_det_eq_of_matrix_lem_6, h_step_hyp_48100⟩ := det_ne_zero_of_matrix_zmod_lem_4 matrix_eq_zero_lem_168
  exact h p K ψ J s V Z ν c hψ hp matrix_eq_zero_lem_168.1 diff_det_eq_of_matrix_lem_6 h_step_hyp_48100 hs coeff_ne_zero_of_val_lem hg hV h_step_hyp_50826 hν h_mem_hyp_1398 IsConvexMeasureExistsPred82 hc

end Arithmetic2.Variants.MatrixLinearNs12
