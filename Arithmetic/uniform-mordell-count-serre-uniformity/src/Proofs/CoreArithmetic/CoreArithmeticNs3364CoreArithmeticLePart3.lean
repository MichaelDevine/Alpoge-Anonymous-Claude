import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364

theorem core_arithmetic_le_lem_1790 {x J : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ J) : x ≤ J ^ (1 / 10 : ℝ) := by
  calc x = (x ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ := (Real.pow_rpow_inv_natCast hx (by norm_num)).symm
    _ ≤ J ^ ((10 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = J ^ (1 / 10 : ℝ) := by norm_num

theorem core_arithmetic_le_lem_3682 : IsCoreArithmeticEqPred2724 := by
  intro _ A d n S b C J t Q h
  have hQ' : (100 : ℝ) ≤ Q := by exact_mod_cast h.prop_fld_278
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by linarith
  have hsq : (100 : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hQ' 2
  have h2 : (Q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 200 := pow_le_pow_right₀ h_step_hyp_9322 (by norm_num)
  have h_le_hyp_9094 : (4000 : ℝ) ≤ t := by linarith [h.prop_fld_270, hsq, h2]
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by linarith
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := by linarith
  have hb : 20 ≤ b := h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_530
  have h_le_hyp_1158 : (1 : ℝ) ≤ t ^ b := one_le_pow₀ core_arithmetic_eq_lem_1284
  have val_fld_1682 : t ^ b ≤ (S.lam : ℝ) := by rw [h.num.lam]; exact Nat.le_ceil _
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by rw [h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    linarith
  have hp : (t ^ (b + 30)) ^ 10 ≤ J := by
    rw [← pow_mul, Nat.mul_comm]; exact h.matrix_linear_mem_of_mvpoly_poly_lem_134.prop_fld_18
  have hx : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := core_arithmetic_le_lem_1790 (by positivity) hp
  have matrix_eq_zero_lem_168 : (0 : ℝ) < J := by linarith [h.matrix_linear_mem_of_mvpoly_poly_lem_134.combinatorics_graph_le_lem_480]
  refine ⟨h_le_hyp_9094, (pow_le_pow_right₀ core_arithmetic_eq_lem_1284 hb).trans val_fld_1682, ?_, hx, ?_⟩
  · have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right polynomial_rings_mem_of_mvpoly_poly_lem_170 (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  · have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log matrix_eq_zero_lem_168).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.matrix_linear_mem_of_mvpoly_poly_lem_134.log_le_lem_222
    rw [Real.exp_neg]
    exact inv_anti₀ matrix_eq_zero_lem_168 hle

end Arithmetic2.E.CoreArithmeticNs3364
