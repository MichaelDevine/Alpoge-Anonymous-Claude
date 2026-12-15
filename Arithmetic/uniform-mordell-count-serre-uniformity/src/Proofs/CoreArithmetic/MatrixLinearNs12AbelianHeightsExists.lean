module
public import Proofs.CoreArithmetic.MatrixLinearNs12CoreArithmeticNs2520

public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Matrix
open scoped MatrixGroups

namespace CoreArithmeticNs2520

variable {p : ℕ} [Fact p.Prime]

theorem abelian_heights_exists_lem_22 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ matrixZmodMatrixDef_20 J) : ∃ s : ZMod p, s * s = 1 ∧ g.1 * J = s • (J * g.1) := by
  simp only [matrixZmodMatrixDef_20, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rcases hg with h | h
  · exact ⟨1, one_mul 1, by rw [h, one_smul]⟩
  · exact ⟨-1, by ring, by rw [h, neg_smul, one_smul]⟩

theorem core_arithmetic_eq_of_matrix_det_lem_4 {J A : Matrix (Fin 2) (Fin 2) (ZMod p)} {s : ZMod p} (hs : s * s = 1)
    (hA : A.det = 1) (h : A * J = s • (J * A)) : A.adjugate * J = s • (J * A.adjugate) := by
  have h1 : A.adjugate * A = 1 := by rw [adjugate_mul, hA, one_smul]
  have h2 : A * A.adjugate = 1 := by rw [mul_adjugate, hA, one_smul]
  have h_mem_hyp_3576 : J * A = s • (A * J) := by rw [h, smul_smul, hs, one_smul]
  calc A.adjugate * J = A.adjugate * (J * A) * A.adjugate := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
    _ = s • (J * A.adjugate) := by
        rw [h_mem_hyp_3576, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem core_arithmetic_eq_of_matrix_det_lem_2 {J A B : Matrix (Fin 2) (Fin 2) (ZMod p)} {s s' : ZMod p}
    (hs : s * s = 1) (hA : A.det = 1) (h_dvd_hyp_154 : A * J = s • (J * A)) (h_le_hyp_8136 : B * J = s' • (J * B)) :
    A.adjugate * B * J = (s * s') • (J * (A.adjugate * B)) := by
  rw [Matrix.mul_assoc, h_le_hyp_8136, Matrix.mul_smul, ← Matrix.mul_assoc, core_arithmetic_eq_of_matrix_det_lem_4 hs hA h_dvd_hyp_154,
    Matrix.smul_mul, smul_smul, Matrix.mul_assoc, mul_comm s' s]

theorem core_arithmetic_eq_zero_of_matrix_det_lem_6 (hp : p ≠ 2) {J H : Matrix (Fin 2) (Fin 2) (ZMod p)} {σ : ZMod p}
    (hσ : σ * σ = 1) (matrix_linear_mem_lem_1702 : J.trace = 0) (diff_det_eq_of_matrix_lem_6 : J.det ≠ 0) (matrix_linear_eq_lem_8896 : H 0 0 = 1) (artin_galois_ne_zero_lem_828 : H 1 0 = 0)
    (h_eq_hyp_3380 : H 1 1 = 1) (h_le_hyp_15222 : H * J = σ • (J * H)) : H 0 1 = 0 := by
  have two : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)
  rw [trace_fin_two] at matrix_linear_mem_lem_1702
  rw [det_fin_two] at diff_det_eq_of_matrix_lem_6
  have h_eq_hyp_3502 := congrFun (congrFun h_le_hyp_15222 0) 0
  have h_eq_hyp_6504 := congrFun (congrFun h_le_hyp_15222 0) 1
  have h_eq_hyp_1310 := congrFun (congrFun h_le_hyp_15222 1) 0
  simp only [mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380] at h_eq_hyp_3502 h_eq_hyp_6504 h_eq_hyp_1310
  by_contra ht
  apply diff_det_eq_of_matrix_lem_6
  rcases mul_self_eq_one_iff.mp hσ with rfl | rfl
  · have hc : J 1 0 = 0 := by
      have : H 0 1 * J 1 0 = 0 := by linear_combination h_eq_hyp_3502
      exact (mul_eq_zero.mp this).resolve_left ht
    have ha : J 0 0 = 0 := by
      have : (2 * H 0 1) * J 0 0 = 0 := by linear_combination -h_eq_hyp_6504 + H 0 1 * matrix_linear_mem_lem_1702
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two ht)
    rw [ha, hc]; ring
  · have hc : J 1 0 = 0 := by
      have : 2 * J 1 0 = 0 := by linear_combination h_eq_hyp_1310
      exact (mul_eq_zero.mp this).resolve_left two
    have ha : J 0 0 = 0 := by
      have : 2 * J 0 0 = 0 := by linear_combination h_eq_hyp_3502 - H 0 1 * hc
      exact (mul_eq_zero.mp this).resolve_left two
    rw [ha, hc]; ring

end CoreArithmeticNs2520

open CoreArithmeticNs2520 in
theorem core_arithmetic_eq_lem_2316 : CoreArithmeticNs2520 := by
  intro p _ hp J matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 g hg g' hg' h_step_hyp_49946 h_step_hyp_48100
  obtain ⟨s, hs, h_step_hyp_36114⟩ := abelian_heights_exists_lem_22 hg
  obtain ⟨s', hs', h_step_hyp_48372⟩ := abelian_heights_exists_lem_22 hg'
  have hA : g.1.det = 1 := g.2
  have hB : g'.1.det = 1 := g'.2
  have h_le_hyp_15222 := core_arithmetic_eq_of_matrix_det_lem_2 hs hA h_step_hyp_36114 h_step_hyp_48372
  have hσ : (s * s') * (s * s') = 1 := by linear_combination (s' * s') * hs + hs'
  have hA' := hA
  have hB' := hB
  rw [det_fin_two] at hA' hB'
  have matrix_linear_eq_lem_8896 : (g.1.adjugate * g'.1) 0 0 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hA' + g.1 0 1 * h_step_hyp_48100 - g.1 1 1 * h_step_hyp_49946
  have artin_galois_ne_zero_lem_828 : (g.1.adjugate * g'.1) 1 0 = 0 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination g.1 1 0 * h_step_hyp_49946 - g.1 0 0 * h_step_hyp_48100
  have h_eq_hyp_3380 : (g.1.adjugate * g'.1) 1 1 = 1 := by
    simp only [adjugate_fin_two, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, empty_val', cons_val_fin_one]
    linear_combination hB' + g'.1 1 1 * h_step_hyp_49946 - g'.1 0 1 * h_step_hyp_48100
  have h_eq_hyp_6922 := core_arithmetic_eq_zero_of_matrix_det_lem_6 hp hσ matrix_linear_mem_lem_1702 diff_det_eq_of_matrix_lem_6 matrix_linear_eq_lem_8896 artin_galois_ne_zero_lem_828 h_eq_hyp_3380 h_le_hyp_15222
  have hH : g.1.adjugate * g'.1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_linear_eq_lem_8896, h_eq_hyp_6922, artin_galois_ne_zero_lem_828, h_eq_hyp_3380]
  apply Subtype.ext
  calc g.1 = g.1 * (g.1.adjugate * g'.1) := by rw [hH, Matrix.mul_one]
    _ = g'.1 := by rw [← Matrix.mul_assoc, mul_adjugate, hA, one_smul, Matrix.one_mul]

end Arithmetic2.Variants.MatrixLinearNs12
