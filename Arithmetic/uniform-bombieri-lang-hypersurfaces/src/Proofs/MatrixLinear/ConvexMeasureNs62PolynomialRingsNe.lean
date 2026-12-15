module
public import Proofs.CoreArithmetic.ConvexMeasureNs62ZmodEqMatrix

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma polynomial_rings_ne_zero_lem_274 {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma zmod_ne_zero_lem_42 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast polynomial_rings_ne_zero_lem_274 (p := p) (n := 2) (by norm_num) (by omega)

private lemma matrix_linear_eq_lem_5300 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J 1 1 = -J 0 0 := by
  have h := matrix_eq_zero_lem_168.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma matrix_det_zmod_ne_zero_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply matrix_eq_zero_lem_168.2 (J 0 0)
  rw [Matrix.det_fin_two, matrix_linear_eq_lem_5300 matrix_eq_zero_lem_168]
  linear_combination -h0

private lemma matrix_zmod_eq_zero_lem_8 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma matrix_det_zmod_ne_zero_lem_12 : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem MatrixLinearNs2686.det_ne_zero_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ IsZmodMatrixZmodExistsPred (1 + J) := by
  have h_step_hyp_13094 := matrix_linear_eq_lem_5300 matrix_eq_zero_lem_168
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, matrix_zmod_eq_zero_lem_8, matrix_det_zmod_ne_zero_lem_12, h_step_hyp_13094]
      ring
    rw [e]
    exact matrix_eq_zero_lem_168.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, h_step_hyp_13094]
      ring
    rw [e]
    exact zmod_ne_zero_lem_42 hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, matrix_zmod_eq_zero_lem_8, smul_eq_mul, mul_zero,
      zero_add] at e
    exact matrix_det_zmod_ne_zero_lem matrix_eq_zero_lem_168 (by rw [e, zero_mul])

theorem MatrixLinearNs2686.matrix_linear_eq_zero_of_matrix_zmod_lem_4 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have h_step_hyp_13094 := matrix_linear_eq_lem_5300 matrix_eq_zero_lem_168
  have matrix_linear_eq_lem_8896 := congrFun (congrFun h 0) 0
  have h_eq_hyp_6922 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, h_step_hyp_13094] at matrix_linear_eq_lem_8896 h_eq_hyp_6922
  have matrix_linear_mem_lem_1702 : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_eq_hyp_6922
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (matrix_det_zmod_ne_zero_lem matrix_eq_zero_lem_168))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    matrix_zmod_eq_zero_lem_8, matrix_det_zmod_ne_zero_lem_12, h_step_hyp_13094, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * matrix_linear_mem_lem_1702 - matrix_linear_eq_lem_8896

private lemma zmod_eq_zero_of_matrix_det_lem_2 (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ IsZmodMatrixZmodExistsPred (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h_step_hyp_13094 := matrix_linear_eq_lem_5300 matrix_eq_zero_lem_168
  have hbc := matrix_det_zmod_ne_zero_lem matrix_eq_zero_lem_168
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h_step_hyp_13094] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h_step_hyp_13094]
    ring

theorem MatrixLinearNs2686.zmod_eq_zero_of_matrix_det_lem (matrix_eq_zero_lem_168 : MatrixLinearNs2686 J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ IsZmodMatrixZmodExistsPred (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := zmod_ne_zero_lem_42 (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine zmod_eq_zero_of_matrix_det_lem_2 matrix_eq_zero_lem_168 h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := polynomial_rings_ne_zero_lem_274 (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact zmod_eq_zero_of_matrix_det_lem_2 matrix_eq_zero_lem_168 h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end Corollaries.ConvexMeasureNs62
