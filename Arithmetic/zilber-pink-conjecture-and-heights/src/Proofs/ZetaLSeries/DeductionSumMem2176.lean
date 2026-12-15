import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928

namespace Deduction
namespace ConvexMeasureNs364

open Complex

private lemma sum_mem_lem_2176 (t : ℝ) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi t := by
  rw [Chebyshev.psi_eq_sum_Icc, Finset.Iic_eq_Icc, Nat.bot_eq_zero]

private lemma log_prime_sum_mem_lem_4 (t : ℝ) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, (if k.Prime then Real.log k else 0) = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, Finset.Iic_eq_Icc, Nat.bot_eq_zero]

private lemma log_lt_lem_44 : Real.log 4 < 7 / 5 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h4]; norm_num at this ⊢; linarith

private lemma log_eq_lem_36 : Real.log 4 / Real.log 2 = 2 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [h4]; field_simp

theorem log_prime_sum_le_lem_20 (t : ℝ) (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k -
        ∑ k ∈ Finset.Iic ⌊t⌋₊, (if k.Prime then Real.log k else 0) ≤
      7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by
  rw [sum_mem_lem_2176, log_prime_sum_mem_lem_4]
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have h_log_hyp_156 : 0 ≤ Real.log t := Real.log_nonneg ht
  have hsq : 0 ≤ √t := Real.sqrt_nonneg t
  have h_step_hyp_36490 : 0 ≤ t ^ (1 / 3 : ℝ) := Real.rpow_nonneg matrix_linear_exists_lem_1318 _
  have h_lt_hyp_74 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhs : 0 ≤ 7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := by positivity
  rcases lt_or_ge t 2 with h2 | h2
  · rw [Chebyshev.psi_eq_zero_of_lt_two h2, Chebyshev.theta_eq_zero_of_lt_two h2, sub_zero]
    exact hrhs
  rw [Chebyshev.psi_eq_theta_add_sum_theta h2, add_sub_cancel_left]
  set N := ⌊Real.log t / Real.log 2⌋₊ with hN
  have h_abs_le_hyp_192 : (N : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (by positivity)
  have h_prod_mem_hyp_4 : ∀ n ∈ Finset.Ioc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤
      Real.log 4 * t ^ (1 / 3 : ℝ) := by
    intro n hn
    have hn3 : (3 : ℝ) ≤ n := by
      have := (Finset.mem_Ioc.mp hn).1
      exact_mod_cast this
    calc Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤ Chebyshev.theta (t ^ (1 / 3 : ℝ)) := by
          apply Chebyshev.theta_mono
          apply Real.rpow_le_rpow_of_exponent_le ht
          exact one_div_le_one_div_of_le (by norm_num) hn3
      _ ≤ Real.log 4 * t ^ (1 / 3 : ℝ) := Chebyshev.theta_le_log4_mul_x h_step_hyp_36490
  have h_sum_mem_hyp_2 : ∑ n ∈ Finset.Ioc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤
      2 * t ^ (1 / 3 : ℝ) * Real.log t := by
    calc ∑ n ∈ Finset.Ioc 2 N, Chebyshev.theta (t ^ ((1 : ℝ) / n))
        ≤ ∑ n ∈ Finset.Ioc 2 N, Real.log 4 * t ^ (1 / 3 : ℝ) := Finset.sum_le_sum h_prod_mem_hyp_4
      _ = ((N - 2 : ℕ) : ℝ) * (Real.log 4 * t ^ (1 / 3 : ℝ)) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      _ ≤ (Real.log t / Real.log 2) * (Real.log 4 * t ^ (1 / 3 : ℝ)) := by
          gcongr
          calc ((N - 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 2
            _ ≤ _ := h_abs_le_hyp_192
      _ = (Real.log 4 / Real.log 2) * t ^ (1 / 3 : ℝ) * Real.log t := by
          field_simp
      _ = 2 * t ^ (1 / 3 : ℝ) * Real.log t := by rw [log_eq_lem_36]
  have h_step_hyp_16252 : Chebyshev.theta (t ^ ((1 : ℝ) / (2 : ℕ))) ≤ 7 / 5 * √t := by
    have he : t ^ ((1 : ℝ) / (2 : ℕ)) = √t := by
      rw [Real.sqrt_eq_rpow]; norm_num
    rw [he]
    calc Chebyshev.theta √t ≤ Real.log 4 * √t := Chebyshev.theta_le_log4_mul_x hsq
      _ ≤ 7 / 5 * √t := by gcongr; exact log_lt_lem_44.le
  rcases lt_or_ge N 2 with hN2 | hN2
  · have : Finset.Icc 2 N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    exact hrhs
  rw [← Finset.add_sum_Ioc_eq_sum_Icc hN2]
  linarith

theorem sum_le_lem_930 (t : ℝ) (ht : 1 ≤ t) :
    ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k ≤ 3 * t := by
  rw [sum_mem_lem_2176]
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have hsq : 0 < √t := Real.sqrt_pos.mpr (by linarith)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have diff_on_diff_exists_lem_8 : Real.log t ≤ 2 * √t / Real.exp 1 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hsq he)
    rw [Real.log_div hsq.ne' he.ne', Real.log_exp, Real.log_sqrt matrix_linear_exists_lem_1318] at h1
    rw [mul_div_assoc]
    linarith
  have hmul : 2 * √t * Real.log t ≤ 4 * t / Real.exp 1 := by
    calc 2 * √t * Real.log t ≤ 2 * √t * (2 * √t / Real.exp 1) := by gcongr
      _ = 4 * (√t * √t) / Real.exp 1 := by ring
      _ = 4 * t / Real.exp 1 := by rw [Real.mul_self_sqrt matrix_linear_exists_lem_1318]
  have h_exp_le_hyp_140 : 4 * t / Real.exp 1 ≤ 3 / 2 * t := by
    rw [div_le_iff₀ he]
    have := Real.exp_one_gt_d9
    nlinarith
  have h4 := log_lt_lem_44
  calc Chebyshev.psi t ≤ Real.log 4 * t + 2 * √t * Real.log t := Chebyshev.psi_le ht
    _ ≤ 3 * t := by nlinarith

end ConvexMeasureNs364
end Deduction
