module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.CoreArithmeticNs2922CoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3314

set_option maxHeartbeats 800000 in
theorem polynomial_rings_prop_of_finrank_lem (C₀ T h Θ Λ r M L R D o CoreArithmeticNs286 h_step_hyp_23374 ch : ℝ) (hC₀ : 1 ≤ C₀) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (prop_fld_1586 : Θ ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ T) (h_eq_hyp_1070 : T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ h)
    (hΛ : (h * T) ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ≤ Λ) (h_mem_hyp_2814 : Real.log (h * T) ≤ Θ) (hr : 1 ≤ r)
    (hrM : r + 1 ≤ M) (h_card_le_hyp_364 : M ≤ Θ) (val_fld_5668 : 1 ≤ L) (h_lt_hyp_1494 : L ≤ Θ)
    (h_le_hyp_8984 : 1000 * C₀ * r ^ 2 * (R + Real.sqrt (M * L) * Real.log T) * (2 / 5 * h) ≤ CoreArithmeticNs286)
    (h_le_hyp_6664 : CoreArithmeticNs286 ≤ 2 / 5 * h * Θ ^ (1000 * C₀)) (hD0 : 0 ≤ D) (hD1 : D ≤ h * T) (hR : 1 ≤ R) (h_le_hyp_1724 : 0 ≤ o)
    (h_le_hyp_1830 : o ≤ T ^ (-(6 / 10 : ℝ))) (h_lt_hyp_468 : 0 ≤ h_step_hyp_23374) (h_le_hyp_8874 : h_step_hyp_23374 ≤ R + o) (h_mem_hyp_4310 : 0 ≤ ch) (h_le_hyp_3038 : ch ≤ (r + 1) ^ 2) :
    let S := (h * T) ^ 3
    let σ := Real.sqrt (M * L) + 1
    let submoduleAbsDef_18 := (r + 1) ^ 2 * (R + T⁻¹)
    let MatrixLinearRingNs4 := ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S
    let MatrixLinearNs910 := submoduleAbsDef_18 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2
    let CoreArithmeticNs578 := MatrixLinearRingNs4 + (r + 2) * T ^ 6 * Real.log S
    let polynomial_rings_exists_lem_684 := (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹
    let ν := Real.sqrt (r ^ 3) * h_step_hyp_23374
    let ϖ := 2 / 5 * h
    let h_eq_hyp_5170 := 3 * (CoreArithmeticNs286 / ϖ) + C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ)
    let h_log_eq_hyp_36 := 10 * CoreArithmeticNs578 + C₀ * (ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S)
    (0 < h ∧ 100 ≤ S ∧ 10 ^ 9 ≤ T ∧ T ≤ S ∧ T ^ 8 ≤ S ∧ 1 / T ≤ T⁻¹ ∧ T⁻¹ ≤ 1 ∧ S ^ 140 ≤ Λ) ∧
    ((r + 1) ^ 2 * (R + 1) ≤ T ∧ (r + 1) ^ 2 * (D + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    (r ≤ T ∧ 1 ≤ σ ∧ σ ≤ T ∧ M * L ≤ σ ^ 2 ∧ MatrixLinearNs910 ≤ T ∧ CoreArithmeticNs578 ≤ S / 10 ^ 9) ∧
    (1 ≤ ϖ ∧ 0 ≤ MatrixLinearNs910 ∧ 0 ≤ polynomial_rings_exists_lem_684 ∧ 0 ≤ CoreArithmeticNs578 ∧ ϖ * (4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 2) + 4 ≤ CoreArithmeticNs286 ∧
      CoreArithmeticNs286 / ϖ + 4 * MatrixLinearNs910 + 4 * polynomial_rings_exists_lem_684 + 10 ≤ T ∧
      C₀ * (10 * CoreArithmeticNs578 + ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S) ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ ≤ T ∧ h_eq_hyp_5170 ≤ T ∧ h_log_eq_hyp_36 ≤ S / 10 ^ 9) ∧
    ((10 * r)⁻¹ * h_eq_hyp_5170 + T⁻¹ ≤ CoreArithmeticNs286 / ϖ + 2 ∧
      (10 * r)⁻¹ * h_log_eq_hyp_36 + T ^ 6 * Real.log S ≤
        (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (h_step_hyp_23374 + 1) ^ 2) + T ^ (10000 * (⌈1000 * C₀⌉₊ + 1)) ∧
      (10 * r)⁻¹ * (C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤ 1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ))) ∧
    ((10 * r)⁻¹ * (C₀ * (ν + polynomial_rings_exists_lem_684 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (h_step_hyp_23374 + 1) ∧
      M * L ≤ T ^ (1 / 1000 : ℝ) ∧ (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 ∧
      (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T) := by
  obtain ⟨K, h_step_hyp_15468⟩ : ∃ K : ℕ, K = ⌈1000 * C₀⌉₊ + 1 := ⟨_, rfl⟩
  rw [← h_step_hyp_15468] at prop_fld_1586 h_eq_hyp_1070 hΛ ⊢
  intro S σ submoduleAbsDef_18 MatrixLinearRingNs4 MatrixLinearNs910 CoreArithmeticNs578 polynomial_rings_exists_lem_684 ν ϖ h_eq_hyp_5170 h_log_eq_hyp_36
  have hSd : S = (h * T) ^ 3 := rfl
  have h_step_hyp_17474 : σ = Real.sqrt (M * L) + 1 := rfl
  have h_step_hyp_35840 : submoduleAbsDef_18 = (r + 1) ^ 2 * (R + T⁻¹) := rfl
  have h_step_hyp_7698 : MatrixLinearRingNs4 = ch * D + (r + 1) ^ 2 * T ^ 6 * Real.log S := rfl
  have h_step_hyp_24732 : MatrixLinearNs910 = submoduleAbsDef_18 + 20 * (r + 1) * σ * (1 + Real.log (σ / T⁻¹)) + r + 2 := rfl
  have h_step_hyp_23908 : CoreArithmeticNs578 = MatrixLinearRingNs4 + (r + 2) * T ^ 6 * Real.log S := rfl
  have h_step_hyp_676 : polynomial_rings_exists_lem_684 = (r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ := rfl
  have h_mem_hyp_3106 : ν = Real.sqrt (r ^ 3) * h_step_hyp_23374 := rfl
  have h_step_hyp_47702 : ϖ = 2 / 5 * h := rfl
  have h_step_hyp_3220 : h_eq_hyp_5170 = 3 * (CoreArithmeticNs286 / ϖ) + C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ) := rfl
  have h_step_hyp_23222 : h_log_eq_hyp_36 = 10 * CoreArithmeticNs578 + C₀ * (ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 + CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ +
      T ^ 6 * Real.log S) := rfl
  clear_value S σ submoduleAbsDef_18 MatrixLinearRingNs4 MatrixLinearNs910 CoreArithmeticNs578 polynomial_rings_exists_lem_684 ν ϖ h_eq_hyp_5170 h_log_eq_hyp_36
  obtain ⟨Q, u, X, Y, hA, h_le_hyp_4704, h_le_hyp_12398, h_le_hyp_5116, h_log_le_hyp_454, h_log_le_hyp_438, mvpoly_poly_eq_lem_932, h_log_le_hyp_902, h_le_hyp_5856, h_le_hyp_12426, h_step_hyp_40650, h_le_hyp_8100, h_step_hyp_16610, h_le_hyp_12294,
      h_eq_hyp_3258, h_le_hyp_1998, h_le_hyp_10652, h_le_hyp_10610, h_le_hyp_4198, h_le_hyp_5988, h_step_hyp_26266, h_le_hyp_14866, h_le_hyp_9226, h_le_hyp_10158, h_step_hyp_47486, h_step_hyp_10428, h_le_hyp_14736, val_fld_3716, hW,
      h_prod_ne_zero_hyp_6, h_step_hyp_32130⟩ :=
    CoreArithmeticNs2922.core_arithmetic_eq_lem_24 C₀ T h Θ Λ r M L R CoreArithmeticNs286 o S σ ϖ K D ch h_step_hyp_23374 submoduleAbsDef_18 MatrixLinearRingNs4 MatrixLinearNs910 CoreArithmeticNs578 polynomial_rings_exists_lem_684 ν h_step_hyp_15468 hC₀ hT hΘ prop_fld_1586 h_eq_hyp_1070 hΛ h_mem_hyp_2814 hr hrM h_card_le_hyp_364 val_fld_5668 h_lt_hyp_1494 h_le_hyp_8984 h_le_hyp_6664 hR h_le_hyp_1830 hSd h_step_hyp_17474 h_step_hyp_47702 hD0 hD1 h_mem_hyp_4310 h_le_hyp_3038 h_le_hyp_1724 h_lt_hyp_468 h_le_hyp_8874 h_step_hyp_35840 h_step_hyp_7698
      h_step_hyp_24732 h_step_hyp_23908 h_step_hyp_676 h_mem_hyp_3106
  unfold CoreArithmeticNs.IsLogSqrtLePred at hA
  obtain ⟨h_step_hyp_19510, hud, h_mem_hyp_2866, h_tot_deg_le_hyp_96, hK, h_le_hyp_10286, val_fld_2864, val_fld_5822, hr0, val_fld_5594, h_le_hyp_2356, h_step_hyp_38076, h_ne_zero_hyp_604, h_step_hyp_9322, h_le_hyp_11640, hQp,
      h_mem_hyp_1032, hQs, h_le_hyp_5276, h_le_hyp_8502, infPlaceFinPlaceDiscrDef, h_step_hyp_26740, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, h_ne_zero_hyp_1776, h_le_hyp_9760, h_le_hyp_6734, h_step_hyp_49914, h_step_hyp_11948, h_eq_hyp_6708, h_step_hyp_33436,
      hu0, h_step_hyp_42156, hu1, h_step_hyp_4510, h_lt_hyp_1206, h_step_hyp_24928, h_le_hyp_15404, htu, finrank_le_lem_38, h_step_hyp_26518, h_step_hyp_15302, h_log_le_hyp_898, h_le_hyp_4734, h_norm_hyp_30, h_mem_hyp_2646,
      h_log_le_hyp_862, h_log_le_hyp_98, h_le_hyp_6850, h_le_hyp_6422, hs0, det_eq_lem_132, hs1, h_supp_hyp_8, hσ1, h_step_hyp_57380, h_step_hyp_59844, val_fld_4140, h_log_le_hyp_160, h_log_le_hyp_748, h_le_hyp_11608,
      h_log_hyp_556, norm_le_lem_480, h_le_hyp_7602, h_sqrt_le_hyp_68, h_le_hyp_8710, val_fld_3994, h_le_hyp_10360, h_le_hyp_10130, h_le_hyp_1384, h_le_hyp_5424, h_le_hyp_2426, h_log_le_hyp_1126, h_log_hyp_266, h_log_hyp_198,
      h_log_le_hyp_202, h_lt_hyp_2270, h_sqrt_le_hyp_90, h_sqrt_le_hyp_56, h_le_hyp_5428, h_sqrt_le_hyp_76, h_sqrt_le_hyp_22, h_sqrt_eq_hyp_6, val_fld_1694, h_le_hyp_1386, h_mem_hyp_2608, h_le_hyp_13162, h_le_hyp_14528, h_le_hyp_10410,
      h_le_hyp_11368, hS, val_fld_6034, hTS, h_le_hyp_5292, h_le_hyp_1528, h_le_hyp_5148⟩ := hA
  have h_lt_hyp_2068 : 0 < (10 * r)⁻¹ := inv_pos.2 (by linarith)
  have h_step_hyp_28416 : (10 * r)⁻¹ * r = 1 / 10 := by rw [mul_inv, inv_mul_cancel_right₀ hr0.ne']; norm_num
  have h_le_hyp_10096 : (10 * r)⁻¹ ≤ 1 / 10 := by
    linarith [mul_le_mul_of_nonneg_left hr h_lt_hyp_2068.le]
  have h_le_hyp_1612 : h_eq_hyp_5170 ≤ T := by
    rw [h_step_hyp_3220]
    have a1 : C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ) ≤ Q * 3 := mul_le_mul h_le_hyp_10360 (by linarith) (by linarith) h_ne_zero_hyp_604.le
    have a2 : 6 * Q ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_604.le
    have a3 := hQp 2 (by norm_num)
    linarith
  have h_le_hyp_2524 : h_log_eq_hyp_36 ≤ S / 10 ^ 9 := by
    rw [h_step_hyp_23222]
    have a1 : 10 * CoreArithmeticNs578 ≤ C₀ * (10 * CoreArithmeticNs578) := le_mul_of_one_le_left (by linarith) hC₀
    linarith
  have h_step_hyp_42448 : C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ) ≤ 1 := by
    have a1 : polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ ≤ 7 * Q ^ 2 * u⁻¹ := by
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 2) h_step_hyp_9322) h_lt_hyp_1206.le
      linarith
    have a2 : C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ) ≤ Q * (7 * Q ^ 2 * u⁻¹) :=
      mul_le_mul h_le_hyp_10360 a1 (by linarith) h_ne_zero_hyp_604.le
    have a3 : 7 * Q ^ 3 * u⁻¹ ≤ Q ^ 4 * u⁻¹ :=
      mul_le_mul_of_nonneg_right (hQs 3 7 (by norm_num)) h_lt_hyp_1206.le
    have polynomial_rings_le_lem_1128 := h_step_hyp_15302 4 (by norm_num)
    linarith
  have h_le_hyp_5948 : (10 * r)⁻¹ * h_eq_hyp_5170 + T⁻¹ ≤ CoreArithmeticNs286 / ϖ + 2 := by
    rw [h_step_hyp_3220]
    have a1 : (10 * r)⁻¹ * (3 * (CoreArithmeticNs286 / ϖ)) ≤ 1 * (CoreArithmeticNs286 / ϖ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_2426
    have a2 : (10 * r)⁻¹ * (C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ)) ≤ (10 * r)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left h_step_hyp_42448 h_lt_hyp_2068.le
    linarith
  have h_log_le_hyp_768 : (10 * r)⁻¹ * h_log_eq_hyp_36 + T ^ 6 * Real.log S ≤
      (10 * r)⁻¹ * (10 * ch * D + 1000 * C₀ * ϖ * r ^ 3 * (h_step_hyp_23374 + 1) ^ 2) + T ^ (10000 * K) := by
    have linear_recurrence_eq_lem_486 : (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 ≤ 1000 * r ^ 3 * (h_step_hyp_23374 + 1) ^ 2 := by
      have a1 : ν + polynomial_rings_exists_lem_684 + 1 ≤ 2 * (r * Real.sqrt r) * (h_step_hyp_23374 + 1) := by
        rw [h_mem_hyp_3106, h_le_hyp_5428]
        linarith [mul_le_mul_of_nonneg_right h_sqrt_le_hyp_76 (by linarith : (0 : ℝ) ≤ h_step_hyp_23374 + 1)]
      have a2 : (ν + polynomial_rings_exists_lem_684 + 1) ^ 2 ≤ (2 * (r * Real.sqrt r) * (h_step_hyp_23374 + 1)) ^ 2 :=
        pow_le_pow_left₀ h_le_hyp_14736 a1 2
      have a3 : (2 * (r * Real.sqrt r) * (h_step_hyp_23374 + 1)) ^ 2 = 4 * r ^ 3 * (h_step_hyp_23374 + 1) ^ 2 := by
        rw [show (2 * (r * Real.sqrt r) * (h_step_hyp_23374 + 1)) ^ 2 = 4 * (r * Real.sqrt r) ^ 2 * (h_step_hyp_23374 + 1) ^ 2 by ring,
          h_sqrt_eq_hyp_6]
      have polynomial_rings_le_lem_1128 : 0 ≤ r ^ 3 * (h_step_hyp_23374 + 1) ^ 2 := mul_nonneg (pow_pos hr0 3).le (sq_nonneg _)
      linarith
    have k1' : C₀ * (ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2) ≤ 1000 * C₀ * ϖ * r ^ 3 * (h_step_hyp_23374 + 1) ^ 2 := by
      have := mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 (mul_nonneg val_fld_5594 h_ne_zero_hyp_1776.le)
      linarith
    obtain ⟨V, h_mem_hyp_744⟩ : ∃ V : ℝ, V = 10 * (((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S)) +
        C₀ * (CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S) := ⟨_, rfl⟩
    have linear_recurrence_eq_lem_500 : 0 ≤ V := by
      rw [h_mem_hyp_744]
      have := mul_nonneg (add_nonneg (sq_nonneg (r + 1)) (by linarith : (0 : ℝ) ≤ r + 2)) h_log_le_hyp_438
      have := mul_nonneg val_fld_5594 (add_nonneg h_log_le_hyp_202 h_log_le_hyp_438)
      linarith
    have linear_recurrence_eq_lem_320 : V + T ^ 6 * Real.log S ≤ T ^ (10000 * K) := by
      rw [h_mem_hyp_744]
      have mvpoly_poly_eq_lem_1986 : T ^ 6 * Real.log S ≤ 3 * Q * T ^ 6 := by
        linarith [mul_le_mul_of_nonneg_left h_log_le_hyp_98 val_fld_1694.le]
      have matrix_linear_eq_lem_4104 : (r + 1) ^ 2 + (r + 2) ≤ 2 * Q ^ 2 := by
        linarith [le_self_pow₀ h_step_hyp_9322 (by norm_num : 2 ≠ 0)]
      have polynomial_rings_eq_lem_4406 : ((r + 1) ^ 2 + (r + 2)) * (T ^ 6 * Real.log S) ≤ (2 * Q ^ 2) * (3 * Q * T ^ 6) :=
        mul_le_mul matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 h_log_le_hyp_438 (by positivity)
      have polynomial_rings_exists_lem_690 : C₀ * (CoreArithmeticNs286 * Real.log (6 * CoreArithmeticNs286) / ϖ + T ^ 6 * Real.log S) ≤
          Q * (3 * Q ^ 2 + 3 * Q * T ^ 6) :=
        mul_le_mul h_le_hyp_10360 (by linarith) (add_nonneg h_log_le_hyp_202 h_log_le_hyp_438) h_ne_zero_hyp_604.le
      have core_arithmetic_le_lem_4402 : Q ^ 3 ≤ Q ^ 3 * T ^ 6 := le_mul_of_one_le_right (pow_pos h_ne_zero_hyp_604 3).le h_le_hyp_1386
      have val_fld_2500 : Q * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_hyp_9322 (by norm_num)) val_fld_1694.le
      have val_fld_2352 : Q ^ 2 * T ^ 6 ≤ Q ^ 3 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (h_mem_hyp_1032 2 3 (by norm_num)) val_fld_1694.le
      have h_eq_hyp_6982 : 70 * Q ^ 3 * T ^ 6 ≤ Q ^ 4 * T ^ 6 :=
        mul_le_mul_of_nonneg_right (hQs 3 70 (by norm_num)) val_fld_1694.le
      have coreArithmeticDef_306 : Q ^ 4 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right (hQp 4 (by norm_num)) val_fld_1694.le
      have coreArithmeticDef_976 : 0 ≤ Q ^ 3 * T ^ 6 := (mul_pos (pow_pos h_ne_zero_hyp_604 3) val_fld_1694).le
      have h_eq_hyp_9614 : T * T ^ 6 ≤ T ^ (10000 * K) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ val_fld_5822 (by omega)
      linarith
    have split : h_log_eq_hyp_36 = 10 * (ch * D) + V + C₀ * (ϖ * (ν + polynomial_rings_exists_lem_684 + 1) ^ 2) := by
      rw [h_step_hyp_23222, h_step_hyp_23908, h_step_hyp_7698, h_mem_hyp_744]; ring
    rw [split]
    have m1 := mul_le_mul_of_nonneg_left k1' h_lt_hyp_2068.le
    have log_sum_prod_exists_lem : (10 * r)⁻¹ * V ≤ V := mul_le_of_le_one_left linear_recurrence_eq_lem_500 (by linarith)
    linarith
  have h_le_hyp_3346 : (10 * r)⁻¹ * (C₀ * (polynomial_rings_exists_lem_684 + T⁻¹ + 1 / ϖ)) + T⁻¹ ≤
      1000 * C₀ * r ^ 2 * o + T ^ (-(9 / 10 : ℝ)) := by
    rw [h_step_hyp_26518, h_step_hyp_676]
    have p1 : (r + 1) ^ 2 ≤ 4 * r ^ 2 := by
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * r + 1) (by linarith : (0 : ℝ) ≤ r - 1)]
    have h_eq_hyp_2872 : (10 * r)⁻¹ * r ^ 2 = r / 10 := by rw [sq, ← mul_assoc, h_step_hyp_28416]; ring
    have c1 : (10 * r)⁻¹ * (r + 1) ^ 2 ≤ 1000 * r ^ 2 := by
      have := mul_le_mul_of_nonneg_left p1 h_lt_hyp_2068.le
      linarith
    have c2 := mul_le_mul_of_nonneg_right c1 (mul_nonneg val_fld_5594 h_le_hyp_1724)
    obtain ⟨G, h_eq_hyp_7670⟩ : ∃ G : ℝ, G = (r + 1) ^ 2 * T⁻¹ + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ :=
      ⟨_, rfl⟩
    have h_le_hyp_12434 : 0 ≤ G := by
      rw [h_eq_hyp_7670]
      have := mul_nonneg (sq_nonneg (r + 1)) matrix_linear_exists_lem_1318.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * r + r + 3) matrix_linear_exists_lem_1318.le
      linarith
    have matrix_linear_eq_lem_12938 : C₀ * G ≤ Q * (2 * Q ^ 2 * T⁻¹) := by
      refine mul_le_mul h_le_hyp_10360 ?_ h_le_hyp_12434 h_ne_zero_hyp_604.le
      rw [h_eq_hyp_7670]
      have d1 := mul_le_mul_of_nonneg_right h_le_hyp_5116 matrix_linear_exists_lem_1318.le
      have d2 := mul_le_mul_of_nonneg_right (by linarith : 2 * r + r + 3 ≤ 3 * Q) matrix_linear_exists_lem_1318.le
      have d3 : 3 * Q + 2 ≤ Q ^ 2 := by
        rw [sq]; linarith [mul_le_mul_of_nonneg_right (by linarith : (5 : ℝ) ≤ Q) h_ne_zero_hyp_604.le]
      have core_arithmetic_le_lem_3474 := mul_le_mul_of_nonneg_right d3 matrix_linear_exists_lem_1318.le
      linarith
    have combinatoricsGraphDef_634 : (10 * r)⁻¹ * (C₀ * G) ≤ C₀ * G :=
      mul_le_of_le_one_left (mul_nonneg val_fld_5594 h_le_hyp_12434) (by linarith)
    have combinatoricsGraphDef_290 : (2 * Q ^ 3 + 1) * T⁻¹ ≤ u * T⁻¹ := by
      refine mul_le_mul_of_nonneg_right ?_ matrix_linear_exists_lem_1318.le
      have e1 : 3 * Q ^ 3 ≤ Q ^ 4 := hQs 3 3 (by norm_num)
      have e2 : Q ^ 4 ≤ Q ^ 1000 := h_mem_hyp_1032 4 1000 (by norm_num)
      have matrix_linear_eq_lem_9940 : 1 ≤ Q ^ 3 := one_le_pow₀ h_step_hyp_9322
      linarith
    have split : C₀ * ((r + 1) ^ 2 * (o + T⁻¹) + (2 * r + r + 3) * T⁻¹ + T⁻¹ + 1 / ϖ) =
        C₀ * (r + 1) ^ 2 * o + C₀ * G := by
      rw [h_eq_hyp_7670]; ring
    rw [split]
    linarith
  have h_sqrt_le_hyp_94 : (10 * r)⁻¹ * (C₀ * (ν + polynomial_rings_exists_lem_684 + 1)) ≤ 1000 * C₀ * Real.sqrt r * (h_step_hyp_23374 + 1) := by
    have h_step_hyp_12400 : (10 * r)⁻¹ * ν = Real.sqrt r * h_step_hyp_23374 / 10 := by
      rw [h_mem_hyp_3106, h_le_hyp_5428]
      calc (10 * r)⁻¹ * (r * Real.sqrt r * h_step_hyp_23374) = ((10 * r)⁻¹ * r) * Real.sqrt r * h_step_hyp_23374 := by ring
        _ = Real.sqrt r * h_step_hyp_23374 / 10 := by rw [h_step_hyp_28416]; ring
    have a1 : (10 * r)⁻¹ * (polynomial_rings_exists_lem_684 + 1) ≤ (10 * r)⁻¹ * 2 := mul_le_mul_of_nonneg_left (by linarith) h_lt_hyp_2068.le
    have a2 : 0 ≤ Real.sqrt r * h_step_hyp_23374 := mul_nonneg h_lt_hyp_2270 h_lt_hyp_468
    have a3 : (10 * r)⁻¹ * (ν + polynomial_rings_exists_lem_684 + 1) ≤ 1000 * Real.sqrt r * (h_step_hyp_23374 + 1) := by linarith
    have := mul_le_mul_of_nonneg_left a3 val_fld_5594
    linarith
  have h_le_hyp_2406 : M * L ≤ T ^ (1 / 1000 : ℝ) := by
    have hw0 : 0 < T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos val_fld_2864 _
    have hw : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    have h_mem_hyp_2872 : Q ^ 10 ≤ T ^ (1 / 1000 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hw0.le ?_
      rw [hw, ← pow_mul]; exact hQp _ (by norm_num)
    have := le_self_pow₀ h_step_hyp_9322 (by norm_num : 10 ≠ 0)
    linarith
  have h_le_hyp_10876 : (10 * r)⁻¹ * (3 * (8 * r)) ≤ 100 := by linarith
  have h_le_hyp_2744 : (10 * r)⁻¹ * (3 * (0 + 2 / ϖ)) ≤ 1000 * C₀ / T := by
    have a1 : 1000 * C₀ / T = 1000 * C₀ * T⁻¹ := div_eq_mul_inv _ _
    have a2 : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
    have a3 : (10 * r)⁻¹ * (1 / ϖ) ≤ 1 / 10 * T⁻¹ := mul_le_mul h_le_hyp_10096 h_eq_hyp_6708 h_step_hyp_11948.le (by norm_num)
    have polynomial_rings_le_lem_1128 : T⁻¹ ≤ C₀ * T⁻¹ := le_mul_of_one_le_left matrix_linear_exists_lem_1318.le hC₀
    rw [a1, a2]
    linarith
  refine ⟨⟨infPlaceFinPlaceDiscrDef, by linarith, h_le_hyp_1528, hTS, h_le_hyp_5292, (one_div T).le, core_arithmetic_eq_lem_1284, h_le_hyp_5148⟩, ⟨mvpoly_poly_eq_lem_932, h_log_le_hyp_902⟩,
    ⟨by linarith, hσ1, h_step_hyp_59844, by rw [h_step_hyp_17474]; linarith [det_eq_lem_132, hs0], h_le_hyp_12294.trans (hQp 4 (by norm_num)), h_le_hyp_10652⟩,
    ⟨h_step_hyp_49914, h_step_hyp_16610, h_le_hyp_10610, h_eq_hyp_3258, h_step_hyp_26266, h_le_hyp_14866, h_step_hyp_32130⟩, ⟨by linarith, h_le_hyp_1612, h_le_hyp_2524⟩, ⟨h_le_hyp_5948, h_log_le_hyp_768, h_le_hyp_3346⟩,
    ⟨h_sqrt_le_hyp_94, h_le_hyp_2406, h_le_hyp_10876, h_le_hyp_2744⟩⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3314
