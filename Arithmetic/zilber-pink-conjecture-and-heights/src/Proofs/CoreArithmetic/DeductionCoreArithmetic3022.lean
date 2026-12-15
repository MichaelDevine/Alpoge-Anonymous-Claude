import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionPolynomialRings944

namespace Deduction
namespace ConvexMeasureNs364

open Complex

private lemma core_arithmetic_prop_lem_3022 (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (val_fld_5668 : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (matrix_linear_exists_lem_1318 : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (h_ne_zero_hyp_1368 : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have h_lt_hyp_998 : 0 < L := by linarith
  have h_ideal_norm_ideal_lt_hyp_12 : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have h_log_supp_eq_hyp : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ h_lt_hyp_998.ne'
  have h_le_hyp_4358 : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ h_ideal_norm_ideal_lt_hyp_12.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr h_lt_hyp_998.le
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr h_ideal_norm_ideal_lt_hyp_12.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left val_fld_5668 hm0, h_log_supp_eq_hyp]
  have schemes_curves_mem_lem_272 : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK core_arithmetic_exists_lem_758, h_le_hyp_4358]
  have matrix_linear_eq_zero_lem_508 : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have core_arithmetic_eq_lem_1694 : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [schemes_curves_mem_lem_272, core_arithmetic_exists_lem_758]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, h_log_supp_eq_hyp, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, h_log_supp_eq_hyp, mul_one]
  have complex_analytic_eq_lem_314 : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have h_step_hyp_35508 : u * L * m = u := by rw [mul_assoc, h_log_supp_eq_hyp, mul_one]
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_left hm1 hs0
  have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left matrix_linear_eq_zero_lem_508 hs0
  have linear_recurrence_eq_lem_360 := mul_le_mul_of_nonneg_left schemes_curves_mem_lem_272 matrix_linear_exists_lem_1318
  have linear_recurrence_iff_lem_14 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1694 matrix_linear_exists_lem_1318
  have core_arithmetic_eq_lem_2278 := mul_le_mul_of_nonneg_left schemes_curves_mem_lem_272 h_lt_hyp_998.le
  have h_eq_hyp_8740 := mul_le_mul_of_nonneg_left val_fld_5668 hs0
  have core_arithmetic_eq_lem_1284 : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have coreArithmeticDef_2204 : 0 ≤ t * k := mul_nonneg matrix_linear_exists_lem_1318 core_arithmetic_exists_lem_758
  have artin_galois_eq_lem_10278 : 0 ≤ t * k ^ 2 := mul_nonneg matrix_linear_exists_lem_1318 (sq_nonneg k)
  obtain ⟨ConvexMeasureGenNs, h_step_hyp_9172⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨ArtinGaloisNs2926, h_le_hyp_2696⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, val_fld_5594⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have matrixLinearDef_486 : ConvexMeasureGenNs ≤ 3 / 2 * s := by
    rw [h_step_hyp_9172]; linarith
  have norm_iff_lem_82 : ArtinGaloisNs2926 + C0 ≤ 3 / 2 * s * L := by
    rw [h_le_hyp_2696, val_fld_5594]; linarith
  have matrix_linear_eq_lem_4104 : 0 ≤ C0 := by
    rw [val_fld_5594]; linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left matrixLinearDef_486 hl
  have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_left norm_iff_lem_82 core_arithmetic_le_lem_1142
  have matrix_linear_ne_zero_lem_334 := mul_le_mul_of_nonneg_right hn matrix_linear_eq_lem_4104
  calc _ = l * ConvexMeasureGenNs + n * ArtinGaloisNs2926 + C0 := by rw [h_step_hyp_9172, h_le_hyp_2696, val_fld_5594, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334]

theorem log_le_lem_824 (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    polynomialRingsDef_944 l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have h_log_eq_hyp_6 := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have val_fld_5668 : 7.95 ≤ Real.log x := by
    have h_le_hyp_2936 : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have matrix_linear_exists_lem_1318 : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h_step_hyp_12000 : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have h_le_hyp_12380 : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have h_lt_hyp_462 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_log_hyp_156 : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log h_lt_hyp_462] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have h_eq_hyp_2556 : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le h_eq_hyp_2556
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_step_hyp_18030 : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have h_ne_zero_hyp_1368 : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold polynomialRingsDef_944
  exact core_arithmetic_prop_lem_3022 l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs val_fld_5668 hL2
    matrix_linear_exists_lem_1318 ht hu h_step_hyp_18030 h_ne_zero_hyp_1368 hA hB0 hB

end ConvexMeasureNs364
end Deduction
