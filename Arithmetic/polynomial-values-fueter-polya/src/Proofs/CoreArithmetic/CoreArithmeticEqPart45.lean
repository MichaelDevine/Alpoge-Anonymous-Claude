module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

theorem Matrix.core_arithmetic_eq_of_matrix_lem_732 {F : Type*} [Field F]
    {A M : Matrix (Fin 2) (Fin 2) F} (hA : ∀ s : F, A ≠ s • 1) (h : Commute M A) :
    ∃ a b : F, M = a • 1 + b • A := by
  have e : ∀ i j, (M * A) i j = (A * M) i j := fun i j => by rw [h.eq]
  have h_step_hyp_49946 := e 0 0
  have matrix_linear_le_lem_662 := e 0 1
  have h_step_hyp_48100 := e 1 0
  have h_step_hyp_13094 := e 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h_step_hyp_49946 matrix_linear_le_lem_662 h_step_hyp_48100 h_step_hyp_13094
  by_cases hb : A 0 1 = 0
  · by_cases hc : A 1 0 = 0
    · have matrix_det_le_of_cont_lem : A 0 0 - A 1 1 ≠ 0 := by
        intro matrix_det_le_of_cont_lem
        refine hA (A 0 0) ?_
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, sub_eq_zero.mp matrix_det_le_of_cont_lem]
      have hy : M 0 1 * (A 0 0 - A 1 1) = 0 := by
        linear_combination (-1 : F) * matrix_linear_le_lem_662 + M 0 0 * hb - M 1 1 * hb
      have hz : M 1 0 * (A 0 0 - A 1 1) = 0 := by
        linear_combination h_step_hyp_48100 - M 1 1 * hc + M 0 0 * hc
      have hy' := (mul_eq_zero.mp hy).resolve_right matrix_det_le_of_cont_lem
      have hz' := (mul_eq_zero.mp hz).resolve_right matrix_det_le_of_cont_lem
      refine ⟨M 0 0 - (M 0 0 - M 1 1) / (A 0 0 - A 1 1) * A 0 0,
        (M 0 0 - M 1 1) / (A 0 0 - A 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, hy', hz']
      field_simp
      ring
    · refine ⟨M 0 0 - M 1 0 / A 1 0 * A 0 0, M 1 0 / A 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      · field_simp
        linear_combination -h_step_hyp_13094
      · field_simp
      · field_simp
        linear_combination h_step_hyp_48100
  · refine ⟨M 0 0 - M 0 1 / A 0 1 * A 0 0, M 0 1 / A 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · field_simp
    · field_simp
      linear_combination -h_step_hyp_49946
    · field_simp
      linear_combination -matrix_linear_le_lem_662
