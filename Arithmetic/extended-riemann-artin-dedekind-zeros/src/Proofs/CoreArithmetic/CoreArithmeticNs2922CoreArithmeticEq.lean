module

public import Proofs.CoreArithmetic.CoreArithmeticNsLogSqrtLe

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3314.CoreArithmeticNs2922

set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_lem_24 (C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ : ℝ) (K : ℕ) (D ch h_step_hyp_23374 submoduleAbsDef_18 MatrixLinearRingNs4 MatrixLinearNs910 CoreArithmeticNs578 polynomial_rings_exists_lem_684 ν : ℝ) (h_step_hyp_15468 : K = ⌈1000 * C₀⌉₊ + 1) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (prop_fld_1586 : Θ ^ (10000 * K) ≤ T) (h_eq_hyp_1070 : T ^ (10000 * K) ≤ h) (hΛ : (h * T) ^ (10000 * K) ≤ Λ)
    (h_mem_hyp_2814 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r) (hrM : r + 1 ≤ M) (h_card_le_hyp_364 : M ≤ Θ) (val_fld_5668 : 1 ≤ L) (h_lt_hyp_1494 : L ≤ Θ)
    (h_le_hyp_8984 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ CoreArithmeticNs286)
    (h_le_hyp_6664 : CoreArithmeticNs286 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hR : 1 ≤ R) (h_le_hyp_1830 : o ≤ T ^ (-(6 / 10 : ℝ)))
    (hSd : S = (h * T) ^ 3) (h_step_hyp_17474 : σ = Real.sqrt (M * L) + 1) (h_step_hyp_47702 : ϖ = 2 / 5 * h)
    (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (h_mem_hyp_4310 : 0 ≤ ch) (h_le_hyp_3038 : ch ≤ (r + 1) ^ 2) (h_le_hyp_1724 : 0 ≤ o) (h_lt_hyp_468 : 0 ≤ h_step_hyp_23374)
    (h_le_hyp_8874 : h_step_hyp_23374 ≤ R + o) (h_step_hyp_35840 : submoduleAbsDef_18 = (r + 1) ^ 2 * (R + T⁻¹))
    (h_step_hyp_7698 : MatrixLinearRingNs4 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S)
    (h_step_hyp_24732 : MatrixLinearNs910 = submoduleAbsDef_18 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2)
    (h_step_hyp_23908 : CoreArithmeticNs578 = MatrixLinearRingNs4 + (r + 2) * T ^ 6 * Real.log S)
    (h_step_hyp_676 : polynomial_rings_exists_lem_684 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹) (h_mem_hyp_3106 : ν = Real.sqrt (r ^ 3) * h_step_hyp_23374) :
    ∃ Q u X Y : ℝ, CoreArithmeticNs.IsLogSqrtLePred C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ K Q u X Y ∧
      (r + 1 ≤ Q) ∧ (r + 2 ≤ Q) ∧ ((r + 1) ^ 2 ≤ Q ^ 2) ∧ (T ^ 6 * Real.log S ≤ 3 * Q * Y) ∧
      (0 ≤ T ^ 6 * Real.log S) ∧ ((r + 1) ^ 2 * (R + 1) ≤ T) ∧
      ((r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧ (0 ≤ submoduleAbsDef_18) ∧
      (0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹))) ∧
      (20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3) ∧ (submoduleAbsDef_18 ≤ 2 * Q ^ 3) ∧ (0 ≤ MatrixLinearNs910) ∧
      (MatrixLinearNs910 ≤ Q ^ 4) ∧ (0 ≤ CoreArithmeticNs578) ∧ (CoreArithmeticNs578 ≤ Q ^ 4 * Y) ∧ (CoreArithmeticNs578 ≤ S / 10 ^ 9) ∧ (0 ≤ polynomial_rings_exists_lem_684) ∧
      (polynomial_rings_exists_lem_684 ≤ 5 * Q ^ 2 * u⁻¹) ∧ (polynomial_rings_exists_lem_684 ≤ 1) ∧ (ϖ * (4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2) + 4 ≤ CoreArithmeticNs286) ∧
      (CoreArithmeticNs286 / ϖ + 4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 10 ≤ T) ∧ (0 ≤ ν) ∧ (h_step_hyp_23374 ≤ 2 * Q) ∧ (ν ≤ 2 * Q ^ 3) ∧
      (ν + polynomial_rings_exists_lem_684 + 1 ≤ 3 * Q ^ 3) ∧ (0 ≤ ν + polynomial_rings_exists_lem_684 + 1) ∧ (ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y) ∧
      (10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S ≤ Q ^ 7 * Y) ∧
      (0 ≤ 10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S) ∧
      (C₀ * (10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) := by
  obtain ⟨Q, u, X, Y, hA⟩ := CoreArithmeticNs.core_arithmetic_eq_lem_24 C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ K h_step_hyp_15468 hC₀ hT hΘ prop_fld_1586 h_eq_hyp_1070 hΛ h_mem_hyp_2814 hr hrM h_card_le_hyp_364 val_fld_5668 h_lt_hyp_1494 h_le_hyp_8984 h_le_hyp_6664 hR h_le_hyp_1830 hSd h_step_hyp_17474 h_step_hyp_47702
  refine ⟨Q, u, X, Y, hA, ?_⟩
  unfold CoreArithmeticNs.IsLogSqrtLePred at hA
  obtain ⟨h_step_hyp_19510, hud, h_mem_hyp_2866, h_tot_deg_le_hyp_96, hK, h_le_hyp_10286, val_fld_2864, val_fld_5822, hr0, val_fld_5594, h_le_hyp_2356, h_step_hyp_38076, h_ne_zero_hyp_604, h_step_hyp_9322, h_le_hyp_11640, hQp,
      h_mem_hyp_1032, hQs, h_le_hyp_5276, h_le_hyp_8502, infPlaceFinPlaceDiscrDef, h_step_hyp_26740, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_ne_zero_hyp_1776, h_le_hyp_9760, h_le_hyp_6734, h_step_hyp_49914, h_step_hyp_11948, h_eq_hyp_6708, h_step_hyp_33436,
      hu0, h_step_hyp_42156, hu1, h_step_hyp_4510, h_lt_hyp_1206, h_step_hyp_24928, h_le_hyp_15404, htu, finrank_le_lem_38, h_step_hyp_26518, h_step_hyp_15302, h_log_le_hyp_898, h_le_hyp_4734, h_norm_hyp_30, h_mem_hyp_2646,
      h_log_le_hyp_862, h_log_le_hyp_98, h_le_hyp_6850, h_le_hyp_6422, hs0, det_eq_lem_132, hs1, h_supp_hyp_8, hσ1, h_step_hyp_57380, h_step_hyp_59844, val_fld_4140, h_log_le_hyp_160, h_log_le_hyp_748, h_le_hyp_11608,
      h_log_hyp_556, norm_le_lem_480, h_le_hyp_7602, h_sqrt_le_hyp_68, h_le_hyp_8710, val_fld_3994, h_le_hyp_10360, h_le_hyp_10130, h_le_hyp_1384, h_le_hyp_5424, h_le_hyp_2426, h_log_le_hyp_1126, h_log_hyp_266, h_log_hyp_198,
      h_log_le_hyp_202, h_lt_hyp_2270, h_sqrt_le_hyp_90, h_sqrt_le_hyp_56, h_le_hyp_5428, h_sqrt_le_hyp_76, h_sqrt_le_hyp_22, h_sqrt_eq_hyp_6, val_fld_1694, h_le_hyp_1386, h_mem_hyp_2608, h_le_hyp_13162, h_le_hyp_14528, h_le_hyp_10410,
      h_le_hyp_11368, hS, val_fld_6034, hTS, h_le_hyp_5292, h_le_hyp_1528, h_le_hyp_5148⟩ := hA
  have h_le_hyp_4704 : r + 1 ≤ Q := by linarith
  have h_le_hyp_12398 : r + 2 ≤ Q := by linarith
  have h_le_hyp_5116 : (r + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by linarith) h_le_hyp_4704 2
  have h_log_le_hyp_454 : T ^ 6 * Real.log S ≤ 3 * Q * Y := by
    linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_98 val_fld_1694.le,
      mul_le_mul_of_nonneg_left h_le_hyp_14528 (by linarith : (0 : ℝ) ≤ 3 * Q)]
  have h_log_le_hyp_438 : 0 ≤ T ^ 6 * Real.log S := mul_nonneg val_fld_1694.le h_log_le_hyp_862
  have mvpoly_poly_eq_lem_932 : (r + 1) ^ 2 * (R + 1) ≤ T := by
    calc (r + 1) ^ 2 * (R + 1) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul h_le_hyp_5116 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
      _ ≤ Q ^ 4 := hQs 3 2 (by norm_num)
      _ ≤ T := hQp 4 (by norm_num)
  have h_log_le_hyp_902 : (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    have e1 : D + T ^ 6 * Real.log S ≤ 4 * Q * Y := by
      linarith [mul_le_mul_of_nonneg_right h_step_hyp_9322 h_mem_hyp_2608]
    calc (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ Q ^ 2 * (4 * Q * Y) :=
          mul_le_mul h_le_hyp_5116 e1 (add_nonneg hD0 h_log_le_hyp_438) (sq_nonneg Q)
      _ = 4 * Q ^ 3 * Y := by ring
      _ ≤ Q ^ 11 * Y :=
          mul_le_mul_of_nonneg_right ((hQs 3 4 (by norm_num)).trans (h_mem_hyp_1032 4 11 (by norm_num))) h_mem_hyp_2608
      _ ≤ S / 10 ^ 9 := val_fld_6034
  have h_le_hyp_5856 : 0 ≤ submoduleAbsDef_18 := by rw [h_step_hyp_35840]; exact mul_nonneg (sq_nonneg _) (by linarith)
  have h_le_hyp_12426 : 0 ≤ 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h_step_hyp_40650 : 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ 20 * Q ^ 3 := by
    have a1 : (r + 1) * σ ≤ Q * Q := mul_le_mul h_le_hyp_4704 h_step_hyp_57380 (by linarith) h_ne_zero_hyp_604.le
    have a2 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤ Q * Q * Q :=
      mul_le_mul a1 h_log_hyp_556 (by linarith) (mul_pos h_ne_zero_hyp_604 h_ne_zero_hyp_604).le
    linarith
  have h_le_hyp_8100 : submoduleAbsDef_18 ≤ 2 * Q ^ 3 := by
    rw [h_step_hyp_35840]
    calc (r + 1) ^ 2 * (R + T⁻¹) ≤ Q ^ 2 * (2 * Q) :=
          mul_le_mul h_le_hyp_5116 (by linarith) (by linarith) (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have h_step_hyp_16610 : 0 ≤ MatrixLinearNs910 := by rw [h_step_hyp_24732]; linarith
  have h_le_hyp_12294 : MatrixLinearNs910 ≤ Q ^ 4 := by
    rw [h_step_hyp_24732]
    have mvpoly_poly_eq_lem_1986 : 23 * Q ^ 3 ≤ Q ^ 4 := hQs 3 23 (by norm_num)
    have polynomial_rings_eq_lem_4406 : Q ≤ Q ^ 3 := le_self_pow₀ h_step_hyp_9322 (by norm_num)
    linarith
  have h_eq_hyp_3258 : 0 ≤ CoreArithmeticNs578 := by
    rw [h_step_hyp_23908, h_step_hyp_7698]
    have := mul_nonneg h_mem_hyp_4310 hD0
    have := mul_nonneg (sq_nonneg (r + 1)) h_log_le_hyp_438
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ r + 2) h_log_le_hyp_438
    linarith
  have h_le_hyp_1998 : CoreArithmeticNs578 ≤ Q ^ 4 * Y := by
    rw [h_step_hyp_23908, h_step_hyp_7698]
    have d1 : ch * D ≤ Q ^ 2 * Y := mul_le_mul (h_le_hyp_3038.trans h_le_hyp_5116) (hD1.trans h_le_hyp_13162) hD0 (sq_nonneg Q)
    have d2 : (r + 1) ^ 2 * (T ^ 6 * Real.log S) ≤ Q ^ 2 * (3 * Q * Y) :=
      mul_le_mul h_le_hyp_5116 h_log_le_hyp_454 h_log_le_hyp_438 (sq_nonneg Q)
    have d3 : (r + 2) * (T ^ 6 * Real.log S) ≤ Q * (3 * Q * Y) := mul_le_mul h_le_hyp_12398 h_log_le_hyp_454 h_log_le_hyp_438 h_ne_zero_hyp_604.le
    have core_arithmetic_le_lem_3474 : Q ^ 2 * Y ≤ Q ^ 3 * Y := mul_le_mul_of_nonneg_right (h_mem_hyp_1032 2 3 (by norm_num)) h_mem_hyp_2608
    have combinatorics_graph_eq_lem_3330 : 7 * Q ^ 3 * Y ≤ Q ^ 4 * Y := mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_mem_hyp_2608
    linarith
  have h_le_hyp_10652 : CoreArithmeticNs578 ≤ S / 10 ^ 9 :=
    calc CoreArithmeticNs578 ≤ Q ^ 4 * Y := h_le_hyp_1998
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (h_mem_hyp_1032 4 11 (by norm_num)) h_mem_hyp_2608
      _ ≤ S / 10 ^ 9 := val_fld_6034
  have h_le_hyp_10610 : 0 ≤ polynomial_rings_exists_lem_684 := by
    rw [h_step_hyp_676]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (by linarith) matrix_linear_exists_lem_1318.le)
  have h_le_hyp_4198 : polynomial_rings_exists_lem_684 ≤ 5 * Q ^ 2 * u⁻¹ := by
    rw [h_step_hyp_676]
    have matrix_linear_le_lem_2040 : (r + 1) ^ 2 * (o + T⁻¹) ≤ Q ^ 2 * (2 * u⁻¹) :=
      mul_le_mul h_le_hyp_5116 (by linarith) (by linarith) (sq_nonneg Q)
    have polynomial_rings_le_lem_1078 : (2 * r + r + 3) * T⁻¹ ≤ (3 * Q) * u⁻¹ := mul_le_mul (by linarith) htu matrix_linear_exists_lem_1318.le (by linarith)
    have core_arithmetic_le_lem_1400 : Q * u⁻¹ ≤ Q ^ 2 * u⁻¹ := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_hyp_9322 (by norm_num)) h_lt_hyp_1206.le
    linarith
  have h_le_hyp_5988 : polynomial_rings_exists_lem_684 ≤ 1 := by
    have := h_step_hyp_15302 3 (by norm_num)
    have h5 : 5 * Q ^ 2 * u⁻¹ ≤ Q ^ 3 * u⁻¹ := mul_le_mul_of_nonneg_right (hQs 2 5 (by norm_num)) h_lt_hyp_1206.le
    linarith
  have h_step_hyp_26266 : ϖ * (4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2) + 4 ≤ CoreArithmeticNs286 := by
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have p2 : submoduleAbsDef_18 ≤ 4 * r ^ 2 * (R + 1) := by
      rw [h_step_hyp_35840]; exact mul_le_mul p1 (by linarith) (by linarith) (by positivity)
    have core_arithmetic_ne_zero_lem_70 : (r + 1) * σ ≤ (2 * r) * (2 * Real.sqrt (M * L)) :=
      mul_le_mul (by linarith) (by rw [h_step_hyp_17474]; linarith) (by linarith) (by linarith)
    have matrix_linear_le_lem_512 : (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) ≤
        (2 * r) * (2 * Real.sqrt (M * L)) * (3 * Real.log T) :=
      mul_le_mul core_arithmetic_ne_zero_lem_70 (by rw [val_fld_4140]; linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
    have core_arithmetic_iff_lem_736 : r * (Real.sqrt (M * L) * Real.log T) ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) :=
      mul_le_mul_of_nonneg_right h_le_hyp_7602 h_sqrt_le_hyp_68
    have matrix_linear_eq_lem_10522 : r ^ 2 ≤ r ^ 2 * R := le_mul_of_one_le_right (by positivity) hR
    have val_fld_5902 : 1000 * (r ^ 2 * (R + Real.sqrt (M * L) * Real.log T)) ≤ X := by
      rw [h_mem_hyp_2866]
      linarith [mul_le_mul_of_nonneg_right hC₀ (mul_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)
        (by linarith : (0 : ℝ) ≤ R + Real.sqrt (M * L) * Real.log T))]
    have h_eq_hyp_2622 : 0 ≤ r ^ 2 * (Real.sqrt (M * L) * Real.log T) := mul_nonneg (sq_nonneg r) h_sqrt_le_hyp_68
    have q : 4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2 + 4 * (1 / ϖ) ≤ X := by
      rw [h_step_hyp_24732]; linarith
    have := mul_le_mul_of_nonneg_left q h_ne_zero_hyp_1776.le
    linarith
  have h_le_hyp_14866 : CoreArithmeticNs286 / ϖ + 4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 10 ≤ T := by
    have a1 : Q ≤ Q ^ 4 := le_self_pow₀ h_step_hyp_9322 (by norm_num)
    have a2 : 6 * Q ^ 4 ≤ Q ^ 5 := hQs 4 6 (by norm_num)
    have a3 := hQp 5 (by norm_num)
    linarith
  have h_le_hyp_9226 : 0 ≤ ν := by rw [h_mem_hyp_3106]; exact mul_nonneg (Real.sqrt_nonneg _) h_lt_hyp_468
  have h_le_hyp_10158 : h_step_hyp_23374 ≤ 2 * Q := by linarith
  have h_step_hyp_47486 : ν ≤ 2 * Q ^ 3 := by
    rw [h_mem_hyp_3106, h_le_hyp_5428]
    calc r * Real.sqrt r * h_step_hyp_23374 ≤ Q ^ 2 * (2 * Q) := mul_le_mul h_sqrt_le_hyp_22 h_le_hyp_10158 h_lt_hyp_468 (sq_nonneg Q)
      _ = 2 * Q ^ 3 := by ring
  have h_step_hyp_10428 : ν + polynomial_rings_exists_lem_684 + 1 ≤ 3 * Q ^ 3 := by
    have := le_self_pow₀ h_step_hyp_9322 (by norm_num : 3 ≠ 0); linarith
  have h_le_hyp_14736 : 0 ≤ ν + polynomial_rings_exists_lem_684 + 1 := by linarith
  have val_fld_3716 : ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 ≤ 9 * Q ^ 6 * Y := by
    have a1 : (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 ≤ (3 * Q ^ 3) ^ 2 := pow_le_pow_left₀ h_le_hyp_14736 h_step_hyp_10428 2
    have a2 : ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 ≤ Y * (3 * Q ^ 3) ^ 2 :=
      mul_le_mul (h_le_hyp_9760.trans h_le_hyp_10410) a1 (sq_nonneg _) h_mem_hyp_2608
    linarith
  have hW : 10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S ≤
      Q ^ 7 * Y := by
    have a1 : Q ^ 4 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (h_mem_hyp_1032 4 6 (by norm_num)) h_mem_hyp_2608
    have a2 : Q ^ 2 * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (h_mem_hyp_1032 2 6 (by norm_num)) h_mem_hyp_2608
    have a3 : Q * Y ≤ Q ^ 6 * Y := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_hyp_9322 (by norm_num)) h_mem_hyp_2608
    have polynomial_rings_le_lem_1128 : 25 * Q ^ 6 * Y ≤ Q ^ 7 * Y := mul_le_mul_of_nonneg_right (hQs 6 25 (by norm_num)) h_mem_hyp_2608
    have polynomial_rings_le_lem_1056 : Q ^ 2 ≤ Q ^ 2 * Y := le_mul_of_one_le_right (sq_nonneg Q) h_le_hyp_11368
    linarith
  have h_prod_ne_zero_hyp_6 : 0 ≤ 10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S := by
    have := mul_nonneg h_ne_zero_hyp_1776.le (sq_nonneg (ν + polynomial_rings_exists_lem_684 + 1)); linarith
  have h_step_hyp_32130 : C₀ * (10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ +
      T ^ 6 * Real.log S) ≤ S / 10 ^ 9 := by
    calc _ ≤ Q * (Q ^ 7 * Y) := mul_le_mul h_le_hyp_10360 hW h_prod_ne_zero_hyp_6 h_ne_zero_hyp_604.le
      _ = Q ^ 8 * Y := by ring
      _ ≤ Q ^ 11 * Y := mul_le_mul_of_nonneg_right (h_mem_hyp_1032 8 11 (by norm_num)) h_mem_hyp_2608
      _ ≤ S / 10 ^ 9 := val_fld_6034
  exact ⟨h_le_hyp_4704, h_le_hyp_12398, h_le_hyp_5116, h_log_le_hyp_454, h_log_le_hyp_438, mvpoly_poly_eq_lem_932, h_log_le_hyp_902, h_le_hyp_5856, h_le_hyp_12426, h_step_hyp_40650, h_le_hyp_8100, h_step_hyp_16610, h_le_hyp_12294,
    h_eq_hyp_3258, h_le_hyp_1998, h_le_hyp_10652, h_le_hyp_10610, h_le_hyp_4198, h_le_hyp_5988, h_step_hyp_26266, h_le_hyp_14866, h_le_hyp_9226, h_le_hyp_10158, h_step_hyp_47486, h_step_hyp_10428, h_le_hyp_14736, val_fld_3716, hW,
    h_prod_ne_zero_hyp_6, h_step_hyp_32130⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3314.CoreArithmeticNs2922
