module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs3672

def matrix_linear_le_of_matrix_lem_2 (k σ hi M T ϖ s : ℝ) : ℝ := k * hi * σ * ϖ + hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T

structure Std (k σ lo hi M Θ T ϖ s Φ K : ℝ) : Prop where
  prop_fld_712 : 1 ≤ k
  prop_fld_318 : 1 ≤ σ
  prop_fld_1610 : σ ≤ s
  convex_measure_le_lem_1730 : 1 ≤ M
  prop_fld_1858 : 2 ≤ Θ
  artin_galois_le_lem_1846 : 100 ≤ T
  prop_fld_1082 : Θ ^ 2 ≤ Φ
  convex_measure_le_lem_4258 : 0 < lo
  convex_measure_le_lem_3348 : lo ≤ hi
  sum_le_lem_802 : 4 * hi ≤ k * σ
  prop_fld_518 : 0 ≤ ϖ
  prop_fld_420 : 100 ≤ K

variable {k σ lo hi M Θ T ϖ s Φ K : ℝ}

theorem Std.sum_eq_lem_2612 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 ≤ k * hi * σ * ϖ ∧ 0 ≤ hi ^ 2 ∧ 0 ≤ M * k ^ 2 * s ∧ 0 ≤ k ^ 2 * σ ^ 2 / T := by
  have hk : 0 ≤ k := by linarith [h.prop_fld_712]
  have hσ : 0 ≤ σ := by linarith [h.prop_fld_318]
  have hhi : 0 ≤ hi := by linarith [h.convex_measure_le_lem_4258, h.convex_measure_le_lem_3348]
  have hM : 0 ≤ M := by linarith [h.convex_measure_le_lem_1730]
  have hs : 0 ≤ s := by linarith [h.prop_fld_318, h.prop_fld_1610]
  have hT : 0 ≤ T := by linarith [h.artin_galois_le_lem_1846]
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg hk hhi) hσ) h.prop_fld_518, sq_nonneg hi,
    mul_nonneg (mul_nonneg hM (sq_nonneg k)) hs, div_nonneg (mul_nonneg (sq_nonneg k) (sq_nonneg σ)) hT⟩

theorem core_arithmetic_le_lem_380 (h : Std k σ lo hi M Θ T ϖ s Φ K) : 0 ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  unfold matrix_linear_le_of_matrix_lem_2
  linarith

theorem Std.core_arithmetic_le_lem_6218 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * hi * σ * ϖ ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ∧ hi ^ 2 ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ∧ M * k ^ 2 * s ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ∧
      k ^ 2 * σ ^ 2 / T ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  unfold matrix_linear_le_of_matrix_lem_2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem Std.core_arithmetic_eq_lem_24 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    0 < k ∧ 0 < σ ∧ 0 < hi ∧ 1 ≤ M ∧ 0 < T⁻¹ ∧ T⁻¹ ≤ 1 ∧ 4 ≤ Φ ∧ Θ ≤ Φ ∧ 4 ≤ Φ * M ∧ 1 ≤ s ∧
      hi ≤ k * σ ∧ 1 ≤ M * k ^ 2 * s ∧ 0 ≤ Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  have hk := h.prop_fld_712
  have hσ := h.prop_fld_318
  have hM := h.convex_measure_le_lem_1730
  have hΘ := h.prop_fld_1858
  have h_eq_hyp_1894 := h.prop_fld_1082
  have hhi : 0 < hi := lt_of_lt_of_le h.convex_measure_le_lem_4258 h.convex_measure_le_lem_3348
  have hs : 1 ≤ s := le_trans hσ h.prop_fld_1610
  have core_arithmetic_eq_lem_1694 : 1 ≤ k ^ 2 := one_le_pow₀ hk
  have hT : 1 ≤ T := by linarith [h.artin_galois_le_lem_1846]
  have h_step_hyp_14000 : 4 ≤ Φ := by nlinarith
  have h_le_hyp_4356 : 4 ≤ Φ * M := by nlinarith
  refine ⟨by linarith, by linarith, hhi, hM, inv_pos.2 (by linarith), inv_le_one_of_one_le₀ hT, h_step_hyp_14000,
    by nlinarith, h_le_hyp_4356, hs, by linarith [h.sum_le_lem_802], ?_, ?_⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM core_arithmetic_eq_lem_1694) hs
  · exact mul_nonneg (by linarith) (core_arithmetic_le_lem_380 h)

theorem Std.core_arithmetic_le_lem_2688 (h : Std k σ lo hi M Θ T ϖ s Φ K) {x : ℝ} (hx : x ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) :
    x ≤ Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, h_le_hyp_4356, -, -, -, -⟩ := h.core_arithmetic_eq_lem_24
  exact hx.trans (le_mul_of_one_le_left (core_arithmetic_le_lem_380 h) (by linarith))

theorem Std.core_arithmetic_le_lem_5374 (h : Std k σ lo hi M Θ T ϖ s Φ K) {c : ℝ} (hc : c ≤ K) :
    c * (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) ≤ K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h_le_hyp_15198⟩ := h.core_arithmetic_eq_lem_24
  have := mul_le_mul_of_nonneg_right hc h_le_hyp_15198
  linarith

theorem Std.core_arithmetic_le_lem_6452 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ : ℝ} (hθ : θ ≤ Φ) :
    θ * (M * k ^ 2 * σ) ≤ Φ * M * (M * k ^ 2 * s) := by
  obtain ⟨hk, hσ, -, hM, -, -, h_step_hyp_14000, h_eq_hyp_1894, -, -, -, -, -⟩ := h.core_arithmetic_eq_lem_24
  have h1 : M * k ^ 2 * σ ≤ M * k ^ 2 * s :=
    mul_le_mul_of_nonneg_left h.prop_fld_1610 (mul_nonneg (by linarith) (sq_nonneg k))
  have h2 : M * k ^ 2 * s ≤ M * (M * k ^ 2 * s) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) (by linarith [h.prop_fld_1610])) hM
  have h3 : 0 ≤ M * k ^ 2 * σ := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg k)) hσ.le
  have := mul_le_mul hθ (h1.trans h2) h3 (by linarith)
  linarith

theorem Std.core_arithmetic_le_lem_4116 (h : Std k σ lo hi M Θ T ϖ s Φ K) {θ x : ℝ} (hθ : θ ≤ Φ) (hx0 : 0 ≤ x)
    (hx : x ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) : θ * M * x ≤ Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_step_hyp_14000, -, -, -, -, -, -⟩ := h.core_arithmetic_eq_lem_24
  exact mul_le_mul (mul_le_mul_of_nonneg_right hθ (by linarith)) hx hx0 (by nlinarith)

theorem Std.core_arithmetic_le_lem_6474 (h : Std k σ lo hi M Θ T ϖ s Φ K) :
    k * (k * σ) * (σ / T ^ 2) ≤ k ^ 2 * σ ^ 2 / T ∧ 0 ≤ k * (k * σ) * (σ / T ^ 2) := by
  obtain ⟨hk, hσ, -, -, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, -, -, -, -, -, -, -⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨-, -, -, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  have val_fld_2864 : 0 < T := by linarith [h.artin_galois_le_lem_1846]
  have e : k * (k * σ) * (σ / T ^ 2) = k ^ 2 * σ ^ 2 / T * T⁻¹ := by field_simp
  refine ⟨?_, ?_⟩
  · rw [e]
    calc k ^ 2 * σ ^ 2 / T * T⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 := mul_le_mul_of_nonneg_left core_arithmetic_eq_lem_1284 matrix_linear_lt_lem_352
      _ = _ := mul_one _
  · rw [e]
    exact mul_nonneg matrix_linear_lt_lem_352 matrix_linear_exists_lem_1318.le

theorem core_arithmetic_le_lem_5876 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S matrix_linear_le_lem_2276 nz : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ) (h_le_hyp_2584 : 0 ≤ matrix_linear_le_lem_2276)
    (prop_fld_2238 : matrix_linear_le_lem_2276 ^ 2 ≤ S + T⁻¹) (h_step_hyp_58812 : 0 ≤ nz) (hnz : nz ≤ σ * matrix_linear_le_lem_2276 + (2 + σ / T ^ 2)) :
    k ^ 2 * nz ^ 2 ≤ k ^ 2 * (σ ^ 2 * S) + K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, -, hM, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_step_hyp_14000, h_eq_hyp_1894, h_le_hyp_4356, hs1, -, h_step_hyp_55982, h_le_hyp_15198⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨-, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h.core_arithmetic_le_lem_6218
  obtain ⟨-, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  have val_fld_5822 : 1 ≤ T := by linarith [h.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < T := by linarith
  have hΘ := h.prop_fld_1858
  have h_card_le_hyp_364 : 2 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have h_eq_hyp_8482 : σ / T ^ 2 ≤ σ := div_le_self hσ.le (one_le_pow₀ val_fld_5822)
  have h_le_hyp_4862 : matrix_linear_le_lem_2276 ≤ M * Θ := by nlinarith [sq_nonneg (matrix_linear_le_lem_2276 - 1)]
  have core_arithmetic_eq_lem_1694 : 0 ≤ k ^ 2 := sq_nonneg k
  have matrix_linear_mem_lem_1776 : nz ^ 2 ≤ (σ * matrix_linear_le_lem_2276 + (2 + σ / T ^ 2)) ^ 2 := pow_le_pow_left₀ h_step_hyp_58812 hnz 2
  have matrix_linear_ne_zero_lem_38 := mul_le_mul_of_nonneg_left matrix_linear_mem_lem_1776 core_arithmetic_eq_lem_1694
  have matrix_linear_mem_lem_616 : k ^ 2 * σ ^ 2 * matrix_linear_le_lem_2276 ^ 2 ≤ k ^ 2 * σ ^ 2 * (S + T⁻¹) :=
    mul_le_mul_of_nonneg_left prop_fld_2238 (mul_nonneg core_arithmetic_eq_lem_1694 (sq_nonneg σ))
  have h_le_hyp_8628 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact polynomial_rings_exists_lem_690
  have f1 : k ^ 2 * σ * matrix_linear_le_lem_2276 ≤ k ^ 2 * σ * (M * Θ) := mul_le_mul_of_nonneg_left h_le_hyp_4862 (mul_nonneg core_arithmetic_eq_lem_1694 hσ.le)
  have h_log_le_hyp_674 := h.core_arithmetic_le_lem_6452 h_eq_hyp_1894
  have h_step_hyp_51728 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (by nlinarith)
  have f2 : k ^ 2 * σ * matrix_linear_le_lem_2276 * (σ / T ^ 2) ≤ k ^ 2 * σ * (M * Θ) * (σ / T ^ 2) := mul_le_mul_of_nonneg_right f1 hu0
  obtain ⟨x1, x0⟩ := h.core_arithmetic_le_lem_6474
  have h_log_le_hyp_206 := h.core_arithmetic_le_lem_4116 h_eq_hyp_1894 x0 (x1.trans polynomial_rings_exists_lem_690)
  have linear_recurrence_eq_lem_228 : k ^ 2 ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 ≤ M * k ^ 2 := le_mul_of_one_le_left core_arithmetic_eq_lem_1694 hM
    have a2 : M * k ^ 2 ≤ M * k ^ 2 * s := le_mul_of_one_le_right (by nlinarith) hs1
    linarith
  have linear_recurrence_eq_lem_836 : k ^ 2 * (σ / T ^ 2) ≤ M * k ^ 2 * s := by
    have a1 : k ^ 2 * (σ / T ^ 2) ≤ k ^ 2 * σ := mul_le_mul_of_nonneg_left h_eq_hyp_8482 core_arithmetic_eq_lem_1694
    have a2 : k ^ 2 * σ ≤ k ^ 2 * s := mul_le_mul_of_nonneg_left h.prop_fld_1610 core_arithmetic_eq_lem_1694
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (by nlinarith) hM
    linarith
  have linear_recurrence_eq_lem_360 : k ^ 2 * (σ / T ^ 2) ^ 2 ≤ k ^ 2 * σ ^ 2 / T := by
    have e : k ^ 2 * (σ / T ^ 2) ^ 2 = k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ := by field_simp <;> ring
    rw [e]
    calc k ^ 2 * σ ^ 2 / T * (T ^ 3)⁻¹ ≤ k ^ 2 * σ ^ 2 / T * 1 :=
          mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)) matrix_linear_lt_lem_352
      _ = _ := mul_one _
  have coreArithmeticDef_2204 := h.core_arithmetic_le_lem_2688 (linear_recurrence_eq_lem_228.trans polynomial_rings_eq_lem_3516)
  have artin_galois_eq_lem_10278 := h.core_arithmetic_le_lem_2688 (linear_recurrence_eq_lem_836.trans polynomial_rings_eq_lem_3516)
  have artin_galois_eq_lem_1364 := h.core_arithmetic_le_lem_2688 (linear_recurrence_eq_lem_360.trans polynomial_rings_exists_lem_690)
  have artin_galois_eq_lem_4184 := h.core_arithmetic_le_lem_2688 h_le_hyp_8628
  have convexMeasureDef_680 := h.core_arithmetic_le_lem_5374 (c := 16) (by linarith [h.prop_fld_420])
  have ex : k ^ 2 * (σ * matrix_linear_le_lem_2276 + (2 + σ / T ^ 2)) ^ 2 = k ^ 2 * σ ^ 2 * matrix_linear_le_lem_2276 ^ 2 + 4 * (k ^ 2 * σ * matrix_linear_le_lem_2276) +
      2 * (k ^ 2 * σ * matrix_linear_le_lem_2276 * (σ / T ^ 2)) + 4 * k ^ 2 + 4 * (k ^ 2 * (σ / T ^ 2)) + k ^ 2 * (σ / T ^ 2) ^ 2 := by ring
  rw [ex] at matrix_linear_ne_zero_lem_38
  linarith

theorem core_arithmetic_le_lem_2200 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg F h_step_hyp_44266 : ℝ} (h_le_hyp_5982 : 0 ≤ h_step_hyp_44266) (h_mem_hyp_398 : h_step_hyp_44266 ≤ Φ)
    (hF : F ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_step_hyp_44266 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    F ≤ k ^ 2 * (σ ^ 2 * S) - 2 * k * (σ * Dg) + K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨-, -, -, hM, -, -, h_step_hyp_14000, -, -, -, -, -, -⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  have core_arithmetic_prop_lem_2620 : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by unfold matrix_linear_le_of_matrix_lem_2; linarith
  have h2 := h.core_arithmetic_le_lem_4116 h_mem_hyp_398 (by linarith) core_arithmetic_prop_lem_2620
  have h3 := h.core_arithmetic_le_lem_5374 (c := 1) (by linarith [h.prop_fld_420])
  linarith

theorem core_arithmetic_le_lem_3366 (h : Std k σ lo hi M Θ T ϖ s Φ K) (mvpoly_poly_coeff_le_lem_128 : ℝ) (h_subset_hyp_160 : 0 ≤ mvpoly_poly_coeff_le_lem_128) (hK : 16 * mvpoly_poly_coeff_le_lem_128 + 3 ≤ K)
    {S matrix_linear_le_lem_2276 sum_exists_of_lin_indep_lem h_step_hyp_58836 wittSubspaceDef_534 : ℝ} (prop_fld_2238 : matrix_linear_le_lem_2276 ^ 2 ≤ S + T⁻¹) (submodule_le_lem_172 : 2 * (k * σ) * h_step_hyp_58836 - (k * σ) ^ 2 * matrix_linear_le_lem_2276 ^ 2 ≤ sum_exists_of_lin_indep_lem ^ 2)
    (hip : k * σ * S + wittSubspaceDef_534 - (mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 * (M * (hi * ϖ + k) + (k + 1) * (2 + σ / T ^ 2) * √M) + k * σ * T⁻¹) ≤ h_step_hyp_58836) :
    k ^ 2 * (σ ^ 2 * S) + 2 * k * σ * wittSubspaceDef_534 - K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ≤ sum_exists_of_lin_indep_lem ^ 2 := by
  obtain ⟨hk, hσ, hhi, hM, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_step_hyp_14000, h_eq_hyp_1894, h_le_hyp_4356, hs1, h_le_hyp_3880, h_step_hyp_55982, h_le_hyp_15198⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h.core_arithmetic_le_lem_6218
  obtain ⟨t1, -, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  have schemes_curves_mem_lem_272 := h.prop_fld_712
  have h_le_hyp_4526 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have h_le_hyp_2356 : Θ ^ 2 ≤ Φ := h.prop_fld_1082
  have h_le_hyp_8716 : 0 ≤ Φ * M := by linarith
  obtain ⟨x1, x0⟩ := h.core_arithmetic_le_lem_6474
  have h_ne_zero_hyp_1544 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  obtain ⟨u, hu⟩ : ∃ u, u = σ / T ^ 2 := ⟨_, rfl⟩
  rw [← hu] at hip x0 x1 h_ne_zero_hyp_1544
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (k + 1) * (2 + u) * √M := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 * (M * (hi * ϖ + k) + Q) + k * σ * T⁻¹ := ⟨_, rfl⟩
  rw [← hQ, ← hE] at hip
  have hc0 : 0 ≤ 2 + u := by linarith
  have hsq : √M ≤ M := by nlinarith [Real.sq_sqrt (show 0 ≤ M by linarith), Real.sqrt_nonneg M]
  have witt_subspace_eq_lem_336 : Q ≤ 2 * k * (2 + u) * M := by
    rw [hQ]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hc0) hsq (Real.sqrt_nonneg _)
      (mul_nonneg (by linarith) hc0)
  have h_le_hyp_8246 : 0 ≤ mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 := mul_nonneg h_subset_hyp_160 (sq_nonneg Θ)
  have core_arithmetic_exists_lem_182 : 2 * (k * σ) * (mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 * Q) ≤ 2 * (k * σ) * (mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 * (2 * k * (2 + u) * M)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left witt_subspace_eq_lem_336 h_le_hyp_8246) (by linarith)
  have artin_galois_eq_lem_3740 : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ = 2 * mvpoly_poly_coeff_le_lem_128 * (Θ ^ 2 * M * (k * hi * σ * ϖ)) +
      2 * mvpoly_poly_coeff_le_lem_128 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 2 * (k * σ) * (mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 * Q) + 3 * (k ^ 2 * σ ^ 2 * T⁻¹) := by
    rw [hE]; ring
  have artin_galois_eq_lem_7932 : 2 * (k * σ) * (mvpoly_poly_coeff_le_lem_128 * Θ ^ 2 * (2 * k * (2 + u) * M)) =
      8 * mvpoly_poly_coeff_le_lem_128 * (Θ ^ 2 * (M * k ^ 2 * σ)) + 4 * mvpoly_poly_coeff_le_lem_128 * (Θ ^ 2 * M * (k * (k * σ) * u)) := by ring
  have h_le_hyp_8628 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact polynomial_rings_exists_lem_690
  have a1 := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_4116 h_le_hyp_2356 t1 mvpoly_poly_eq_lem_1986) h_subset_hyp_160
  have a2 := mul_le_mul_of_nonneg_left
    ((h.core_arithmetic_le_lem_6452 h_le_hyp_2356).trans (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 h_le_hyp_8716)) h_subset_hyp_160
  have a3 := mul_le_mul_of_nonneg_left (h.core_arithmetic_le_lem_4116 h_le_hyp_2356 x0 (x1.trans polynomial_rings_exists_lem_690)) h_subset_hyp_160
  have polynomial_rings_le_lem_1056 := h.core_arithmetic_le_lem_2688 h_le_hyp_8628
  have convexMeasureDef_680 := h.core_arithmetic_le_lem_5374 (c := 16 * mvpoly_poly_coeff_le_lem_128 + 3) hK
  have key : 2 * (k * σ) * E + (k * σ) ^ 2 * T⁻¹ ≤ K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
    rw [artin_galois_eq_lem_3740]
    have := core_arithmetic_exists_lem_182.trans_eq artin_galois_eq_lem_7932
    linarith
  have l1 := mul_le_mul_of_nonneg_left hip (by linarith : 0 ≤ 2 * (k * σ))
  have sqrtNormIntegralDef : (k * σ) ^ 2 * matrix_linear_le_lem_2276 ^ 2 ≤ (k * σ) ^ 2 * (S + T⁻¹) := mul_le_mul_of_nonneg_left prop_fld_2238 (sq_nonneg _)
  linarith

theorem core_arithmetic_le_lem_2960 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ms mU matrixLinearDef_444 h_step_hyp_28010 h_step_hyp_44820 : ℝ} (hm : ms = mU + matrixLinearDef_444) (hm0 : 0 ≤ ms)
    (core_arithmetic_le_lem_1142 : 0 ≤ h_step_hyp_28010) (hn : h_step_hyp_28010 ^ 2 ≤ M * Θ) (hsum : k * (-(σ * (ms + T⁻¹)) - (2 + σ / T ^ 2) * h_step_hyp_28010) ≤ h_step_hyp_44820) :
    -(k * hi * (σ * matrixLinearDef_444 + σ * mU)) - K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ≤ hi * h_step_hyp_44820 := by
  obtain ⟨hk, hσ, hhi, hM, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_step_hyp_14000, h_eq_hyp_1894, h_le_hyp_4356, hs1, h_le_hyp_3880, h_step_hyp_55982, h_le_hyp_15198⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨-, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h.core_arithmetic_le_lem_6218
  have hΘ := h.prop_fld_1858
  have h_card_le_hyp_364 : 1 ≤ M * Θ := by nlinarith
  have hnle : h_step_hyp_28010 ≤ M * Θ := by nlinarith
  have hu0 : 0 ≤ σ / T ^ 2 := div_nonneg hσ.le (sq_nonneg T)
  have e0 := mul_le_mul_of_nonneg_left hsum hhi.le
  have h_le_hyp_8628 : k ^ 2 * σ ^ 2 * T⁻¹ ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by rw [← div_eq_mul_inv]; exact polynomial_rings_exists_lem_690
  have a1 : k * σ * T⁻¹ * hi ≤ k * σ * T⁻¹ * (k * σ) :=
    mul_le_mul_of_nonneg_left h_le_hyp_3880 (mul_nonneg (mul_nonneg hk.le hσ.le) matrix_linear_exists_lem_1318.le)
  have h_le_hyp_4932 := h.core_arithmetic_le_lem_2688 h_le_hyp_8628
  have h_le_hyp_11234 : k * hi ≤ k * (k * σ) := mul_le_mul_of_nonneg_left h_le_hyp_3880 hk.le
  have a2 : k * hi * h_step_hyp_28010 ≤ k * (k * σ) * (M * Θ) :=
    mul_le_mul h_le_hyp_11234 hnle core_arithmetic_le_lem_1142 (mul_nonneg hk.le (mul_nonneg hk.le hσ.le))
  have a2' := (h.core_arithmetic_le_lem_6452 h_eq_hyp_1894).trans (mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (by nlinarith))
  have a3 : k * hi * (σ / T ^ 2) * h_step_hyp_28010 ≤ k * (k * σ) * (σ / T ^ 2) * (M * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_le_hyp_11234 hu0) hnle core_arithmetic_le_lem_1142
      (mul_nonneg (mul_nonneg hk.le (mul_nonneg hk.le hσ.le)) hu0)
  obtain ⟨x1, x0⟩ := h.core_arithmetic_le_lem_6474
  have h_le_hyp_9558 := h.core_arithmetic_le_lem_4116 h_eq_hyp_1894 x0 (x1.trans polynomial_rings_exists_lem_690)
  have convexMeasureDef_680 := h.core_arithmetic_le_lem_5374 (c := 4) (by linarith [h.prop_fld_420])
  subst hm
  linarith

theorem core_arithmetic_le_lem_812 (h : Std k σ lo hi M Θ T ϖ s Φ K) {ny h_step_hyp_52440 : ℝ} (h_eq_hyp_786 : 0 ≤ ny) (hny : ny ≤ hi * h_step_hyp_52440 + 2)
    (h_le_hyp_9282 : 0 ≤ h_step_hyp_52440) (h_ne_zero_hyp_980 : h_step_hyp_52440 ^ 2 ≤ M * Θ) : ny ^ 2 ≤ K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_step_hyp_14000, h_eq_hyp_1894, h_le_hyp_4356, hs1, h_le_hyp_3880, h_step_hyp_55982, h_le_hyp_15198⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, -⟩ := h.core_arithmetic_le_lem_6218
  have e1 : ny ^ 2 ≤ (hi * h_step_hyp_52440 + 2) ^ 2 := pow_le_pow_left₀ h_eq_hyp_786 hny 2
  have e2 : (hi * h_step_hyp_52440 + 2) ^ 2 ≤ 2 * (hi ^ 2 * h_step_hyp_52440 ^ 2) + 8 := by nlinarith [sq_nonneg (hi * h_step_hyp_52440 - 2)]
  have matrix_linear_eq_lem_9940 : hi ^ 2 * h_step_hyp_52440 ^ 2 ≤ hi ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left h_ne_zero_hyp_980 (sq_nonneg hi)
  have matrix_linear_eq_lem_662 := h.core_arithmetic_le_lem_4116 h_eq_hyp_1894 (sq_nonneg hi) polynomial_rings_eq_lem_4406
  have core_arithmetic_eq_lem_18972 : (8 : ℝ) ≤ 2 * (Φ * M * (M * k ^ 2 * s)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 h_le_hyp_4356) (sub_nonneg.2 h_step_hyp_55982)]
  have h_eq_hyp_5750 : Φ * M * (M * k ^ 2 * s) ≤ Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (by linarith)
  have convexMeasureDef_680 := h.core_arithmetic_le_lem_5374 (c := 4) (by linarith [h.prop_fld_420])
  linarith

theorem combinatorics_graph_le_lem_3158 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by nlinarith

theorem core_arithmetic_le_lem_4492 (h : Std k σ lo hi M Θ T ϖ s Φ K) {S Dg sum_exists_of_lin_indep_lem h_step_hyp_44266 : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ M * Θ)
    (h_eq_hyp_986 : -(M * Θ * hi) ≤ Dg) (h_le_hyp_5982 : 0 ≤ h_step_hyp_44266) (h_mem_hyp_398 : h_step_hyp_44266 ≤ Φ) (matrix_linear_prop_lem_2316 : 0 ≤ sum_exists_of_lin_indep_lem)
    (submodule_le_lem_172 : sum_exists_of_lin_indep_lem ^ 2 ≤ k ^ 2 * σ ^ 2 * S - 2 * k * σ * Dg + h_step_hyp_44266 * M * (hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T)) :
    2 * sum_exists_of_lin_indep_lem ≤ K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
  obtain ⟨hk, hσ, hhi, hM, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_step_hyp_14000, h_eq_hyp_1894, h_le_hyp_4356, hs1, h_le_hyp_3880, h_step_hyp_55982, h_le_hyp_15198⟩ := h.core_arithmetic_eq_lem_24
  obtain ⟨-, -, polynomial_rings_eq_lem_3516, -⟩ := h.core_arithmetic_le_lem_6218
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := h.sum_eq_lem_2612
  have hΘ := h.prop_fld_1858
  have h_le_hyp_4526 : 0 ≤ k * σ := mul_nonneg hk.le hσ.le
  have hB0 := core_arithmetic_le_lem_380 h
  have hB1 : 1 ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := h_step_hyp_55982.trans polynomial_rings_eq_lem_3516
  have core_arithmetic_prop_lem_2620 : hi ^ 2 + M * k ^ 2 * s + k ^ 2 * σ ^ 2 / T ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by unfold matrix_linear_le_of_matrix_lem_2; linarith
  have d3 := h.core_arithmetic_le_lem_4116 h_mem_hyp_398 (by linarith) core_arithmetic_prop_lem_2620
  have d1 : k ^ 2 * σ ^ 2 * S ≤ k ^ 2 * σ ^ 2 * (M * Θ) := mul_le_mul_of_nonneg_left hS (by positivity)
  have d2 : 2 * k * σ * (-Dg) ≤ 2 * k * σ * (M * Θ * hi) :=
    mul_le_mul_of_nonneg_left (neg_le.mp h_eq_hyp_986) (by linarith)
  have combinatorics_graph_eq_lem_3330 : 2 * k * σ * (M * Θ) * hi ≤ 2 * k * σ * (M * Θ) * (k * σ / 4) :=
    mul_le_mul_of_nonneg_left (by linarith [h.sum_le_lem_802]) (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
  have e1 : k * σ ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
    have a1 : k * σ ≤ k * s := mul_le_mul_of_nonneg_left h.prop_fld_1610 hk.le
    have a2 := mul_le_mul_of_nonneg_right h.prop_fld_712 (mul_nonneg hk.le (by linarith : (0 : ℝ) ≤ s))
    have a3 : k ^ 2 * s ≤ M * (k ^ 2 * s) := le_mul_of_one_le_left (mul_nonneg (sq_nonneg k) (by linarith)) hM
    linarith
  have matrix_eq_zero_lem_198 : (k * σ) ^ 2 ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ^ 2 := pow_le_pow_left₀ h_le_hyp_4526 e1 2
  have h_le_hyp_7902 : (k * σ) ^ 2 * (M * Θ) ≤ matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ^ 2 * (Φ * M) :=
    mul_le_mul matrix_eq_zero_lem_198 (by have := mul_le_mul_of_nonneg_left h_eq_hyp_1894 (by linarith : (0 : ℝ) ≤ M); linarith)
      (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h_val_hyp_214 : 4 ≤ Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
    have := mul_le_mul h_le_hyp_4356 hB1 (by norm_num) (by linarith); linarith
  have h_step_hyp_39832 : 4 * (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ^ 2) ≤ (Φ * M) * (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s ^ 2) :=
    mul_le_mul_of_nonneg_right h_le_hyp_4356 (mul_nonneg (by linarith) (sq_nonneg _))
  have h_step_hyp_29284 : 4 * (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) ≤ (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) * (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) :=
    mul_le_mul_of_nonneg_right h_val_hyp_214 h_le_hyp_15198
  have hK2 : (10000 : ℝ) ≤ K ^ 2 := by
    have := mul_le_mul h.prop_fld_420 h.prop_fld_420 (by norm_num) (by linarith [h.prop_fld_420]); linarith
  have abelianHeightsDef_568 := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s))
  have hsq : (2 * sum_exists_of_lin_indep_lem) ^ 2 ≤ (K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s) ^ 2 := by linarith
  have hW : 0 ≤ K * Φ * M * matrix_linear_le_of_matrix_lem_2 k σ hi M T ϖ s := by
    have := h.core_arithmetic_le_lem_5374 (c := 0) (by linarith [h.prop_fld_420]); linarith
  exact combinatorics_graph_le_lem_3158 hW hsq

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs3672
