module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.ConvexMeasure.ConvexMeasureNs1482LogExists26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs608LogCardLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs1262

open ArtinDedekindLSeries.Base AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.MatrixLinearNs28

namespace CoreArithmeticNs2258

theorem log_le_lem_1100 {Θ κ m idealNormIdealDiscrDef_2 LinearRecurrenceNs138 : ℝ} (hΘ : 100 ≤ Θ) (h_le_hyp_2576 : 1 ≤ κ) (h_le_hyp_4042 : κ ≤ Θ) (hm1 : 1 ≤ m)
    (h_le_hyp_6188 : m ≤ Θ) (h_ne_zero_hyp_96 : 0 ≤ idealNormIdealDiscrDef_2) (h_log_ne_zero_hyp : idealNormIdealDiscrDef_2 ≤ Θ) (h_le_hyp_10382 : 0 ≤ LinearRecurrenceNs138) (h_le_hyp_808 : LinearRecurrenceNs138 + 2 ≤ Θ) :
    ∃ σ : ℝ, 1 ≤ σ ∧ σ ≤ Θ ^ 3 ∧
      κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) ≤ σ ^ 2 := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_9056 : (1 : ℝ) ≤ κ * m := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 hm1
  have h_log_le_hyp_646 : 0 ≤ Real.log (κ * m) := Real.log_nonneg h_le_hyp_9056
  have h_log_hyp_126 : Real.log (κ * m) ≤ Θ ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < κ * m)
    have h2 : κ * m ≤ Θ * Θ := mul_le_mul h_le_hyp_4042 h_le_hyp_6188 (by linarith) (by linarith)
    nlinarith
  have h_eq_zero_hyp_18 : 0 ≤ idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m) := by positivity
  have core_arithmetic_prop_lem_2620 : idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m) ≤ 3 * Θ ^ 3 := by
    have h1 : (LinearRecurrenceNs138 + 2) * m ≤ Θ * Θ := mul_le_mul h_le_hyp_808 h_le_hyp_6188 (by linarith) (by linarith)
    have h2 : (LinearRecurrenceNs138 + 2) * Real.log (κ * m) ≤ Θ * Θ ^ 2 := mul_le_mul h_le_hyp_808 h_log_hyp_126 h_log_le_hyp_646 (by linarith)
    have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
    have h4 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ h_le_hyp_10286 (by norm_num)
    have e1 : Θ * Θ = Θ ^ 2 := by ring
    have e2 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
    linarith
  have hQ : κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1 ≤ (Θ ^ 3) ^ 2 := by
    have h1 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_le_hyp_4042 (by linarith) (by linarith) (by linarith)
    have h2 : κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) ≤
        Θ * (2 * Θ) * (3 * Θ ^ 3) := mul_le_mul h1 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 (by positivity)
    have h5 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_le_hyp_10286
    have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e1 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
    have e2 : Θ * Θ ^ 5 = (Θ ^ 3) ^ 2 := by ring
    linarith
  have h_ne_zero_hyp_604 : 0 ≤ κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) := by positivity
  refine ⟨Real.sqrt (κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1), ?_, ?_, ?_⟩
  · simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤
      κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * Real.log (κ * m)) + 1)
  · calc _ ≤ Real.sqrt ((Θ ^ 3) ^ 2) := Real.sqrt_le_sqrt hQ
      _ = Θ ^ 3 := Real.sqrt_sq (by positivity)
  · rw [Real.sq_sqrt (by linarith)]; linarith

theorem core_arithmetic_le_lem_596 {m Λ e E : ℝ} (hm1 : 1 ≤ m) (h_le_hyp_6862 : 0 ≤ Λ) (he : 0 ≤ e) (hE : 0 ≤ E) :
    (5 * m)⁻¹ * (Λ + 2 * (5 * m)) ≤ Λ + 2 ∧ (5 * m)⁻¹ * e ≤ e + E := by
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have abs_eq_lem_1044 : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h1 := mul_le_mul_of_nonneg_right hc1 h_le_hyp_6862
  have h2 := mul_le_mul_of_nonneg_right hc1 he
  have e1 : (5 * m)⁻¹ * (Λ + 2 * (5 * m)) = (5 * m)⁻¹ * Λ + 2 * ((5 * m)⁻¹ * (5 * m)) := by ring
  refine ⟨?_, ?_⟩
  · rw [e1, abs_eq_lem_1044]; linarith
  · linarith

set_option maxHeartbeats 800000 in
theorem core_arithmetic_le_of_log_lem_24 {T h Θ m σ R' D o : ℝ} (ω : ConvexMeasureNs10) (hT : 100 ≤ T) (hΘ : 100 ≤ Θ)
    (h_eq_hyp_7168 : Θ ^ 1300 ≤ T) (h_le_hyp_12710 : T ^ 1300 ≤ h) (h_log_hyp_176 : Real.log (h * T) ≤ Θ)
    (hw : (h * T) ^ 1300 ≤ ω.Λ) (hm1 : 1 ≤ m) (h_le_hyp_6188 : m ≤ Θ) (hσ1 : 1 ≤ σ) (h_step_hyp_45820 : σ ≤ Θ ^ 3)
    (hR1 : 1 ≤ R') (hRT : R' ≤ T ^ (1 / 2 : ℝ)) (hD0 : 0 ≤ D) (h_eq_hyp_6942 : D ≤ h * T) (ho : 0 ≤ o) :
    ConvexMeasureStruct30 ((h * T) ^ 9) (T ^ 2) T⁻¹ ∧ (5 * m)⁻¹ ≤ T ^ 2 ∧ 5 * m ≤ T ^ 2 ∧ R' ≤ T ^ 2 ∧ σ ≤ T ^ 2 ∧
    D ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (h * T) ^ 9 / 10 ^ 9 ∧
    R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹ ≤ T ^ 2 ∧
    D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤
      (h * T) ^ 9 / 10 ^ 9 ∧
    (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) + T⁻¹ ≤ R' + Θ ^ 5 ∧
    (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) +
      (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ (5 * m)⁻¹ * D + T ^ 1300 ∧
    (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) + T⁻¹ ≤ o + T ^ (-(49 / 50 : ℝ)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_1720 : ∀ k : ℕ, k ≤ 1300 → Θ ^ k ≤ T := fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans h_eq_hyp_7168
  have h_le_hyp_2942 : T ≤ T ^ 1300 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h_eq_hyp_1070 : T ≤ h := h_le_hyp_2942.trans h_le_hyp_12710
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by linarith
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_5430 : T ≤ h * T := le_mul_of_one_le_left val_fld_2864.le h_step_hyp_26740
  have h_norm_hyp_30 : Real.log T ≤ Θ := (Real.log_le_log val_fld_2864 h_le_hyp_5430).trans h_log_hyp_176
  have prop_fld_1586 : Θ ≤ T := by simpa using h_le_hyp_1720 1 (by norm_num)
  have h_le_hyp_2042 : Θ ^ 3 ≤ T := h_le_hyp_1720 3 (by norm_num)
  have h_le_hyp_13736 : Θ ^ 6 ≤ T := h_le_hyp_1720 6 (by norm_num)
  have h_ne_zero_hyp_2010 : (10 : ℝ) ^ 10 ≤ T := by
    have : (100 : ℝ) ^ 5 ≤ Θ ^ 5 := pow_le_pow_left₀ (by norm_num) hΘ 5
    have h5 : Θ ^ 5 ≤ T := h_le_hyp_1720 5 (by norm_num)
    norm_num at this ⊢; linarith
  have h_step_hyp_26376 : 100 * T ≤ T ^ 2 := by
    calc 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT val_fld_2864.le
      _ = T ^ 2 := by ring
  have h_lt_hyp_388 : 0 < T⁻¹ := inv_pos.mpr val_fld_2864
  have h_le_hyp_13038 : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ val_fld_5822
  have h_step_hyp_59844 : σ ≤ T := h_step_hyp_45820.trans h_le_hyp_2042
  have h_le_hyp_2458 : R' ≤ T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 2 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at this; linarith
  have h_card_lt_hyp : ConvexMeasureStruct30 ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
    have h_eq_hyp_32 : h * T ≤ (h * T) ^ 9 := le_self_pow₀ h_le_hyp_4734 (by norm_num)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · have := pow_le_pow_left₀ (by norm_num) h_ne_zero_hyp_2010 2
      norm_num at this ⊢; linarith
    · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_le_hyp_5430 2
      have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ h_le_hyp_4734 (by norm_num)
      linarith
    · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
        have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
        have e2 : (T * T) ^ 9 = T ^ 18 := by ring
        rw [e1, e2]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
      have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_eq_hyp_1070 val_fld_2864.le) 9
      linarith
    · rw [one_div]; exact inv_anti₀ val_fld_2864 (by linarith only [h_step_hyp_26376, hT])
    · exact h_le_hyp_13038
    · refine ⟨ω, ?_⟩
      rw [← pow_mul]
      exact (pow_le_pow_right₀ h_le_hyp_4734 (by norm_num)).trans hw
  have h_log_le_hyp_474 : 0 ≤ Real.log (σ / T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hσ1 val_fld_5822)
  have h_log_hyp_352 : Real.log (σ / T⁻¹) ≤ 2 * Θ := by
    rw [div_inv_eq_mul]
    have h1 : Real.log (σ * T) ≤ Real.log (T * T) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right h_step_hyp_59844 val_fld_2864.le)
    have h2 : Real.log (T * T) = 2 * Real.log T := by
      rw [Real.log_mul (by positivity) (by positivity)]; ring
    linarith only [h1, h2, h_norm_hyp_30]
  have hP0 : 0 ≤ σ * (1 + Real.log (σ / T⁻¹)) := by positivity
  have hP : σ * (1 + Real.log (σ / T⁻¹)) ≤ Θ ^ 3 * (3 * Θ) :=
    mul_le_mul h_step_hyp_45820 (by linarith) (by linarith) (by positivity)
  have h_eq_hyp_7688 : 5 * m * (σ * (1 + Real.log (σ / T⁻¹))) ≤ 5 * Θ * (Θ ^ 3 * (3 * Θ)) :=
    mul_le_mul (by linarith) hP hP0 (by positivity)
  have h_le_hyp_15298 : 100 * Θ ^ 5 ≤ Θ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 5)
    have e : Θ * Θ ^ 5 = Θ ^ 6 := by ring
    linarith
  have h_le_hyp_11370 : 100 * Θ ^ 4 ≤ Θ ^ 5 := by
    have := mul_le_mul_of_nonneg_right hΘ (by positivity : (0 : ℝ) ≤ Θ ^ 4)
    have e : Θ * Θ ^ 4 = Θ ^ 5 := by ring
    linarith
  have coreArithmeticDef_660 : 5 * Θ * (Θ ^ 3 * (3 * Θ)) = 15 * Θ ^ 5 := by ring
  have h_step_hyp_30730 : Θ ^ 3 * (3 * Θ) = 3 * Θ ^ 4 := by ring
  have coreArithmeticDef_1016 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 =
      R' + 20 * (5 * m * (σ * (1 + Real.log (σ / T⁻¹)))) + 1 := by ring
  have norm_le_lem_480 : R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 ≤ 5 * T := by
    rw [coreArithmeticDef_1016]; linarith only [h_le_hyp_2458, h_eq_hyp_7688, coreArithmeticDef_660, h_le_hyp_15298, h_le_hyp_13736, val_fld_5822]
  have h_mem_hyp_2646 : Real.log ((h * T) ^ 9) = 9 * Real.log (h * T) := by
    rw [Real.log_pow]; push_cast; ring
  have h_log_le_hyp_514 : 0 ≤ Real.log (h * T) := Real.log_nonneg h_le_hyp_4734
  have h_le_hyp_5094 : 0 ≤ (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) := by rw [h_mem_hyp_2646]; positivity
  have h_norm_le_hyp_38 : (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) ≤ T ^ 13 := by
    rw [h_mem_hyp_2646]
    have e : (T ^ 2) ^ 6 = T ^ 12 := by ring
    rw [e]
    have h_le_hyp_6636 : 9 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h_le_hyp_2356 : Θ ^ 2 ≤ T := h_le_hyp_1720 2 (by norm_num)
    have core_arithmetic_eq_lem_2660 : Θ * Θ = Θ ^ 2 := by ring
    have h_eq_hyp_32 : 9 * Real.log (h * T) ≤ T := by linarith only [h_le_hyp_6636, h_le_hyp_2356, core_arithmetic_eq_lem_2660, h_log_hyp_176]
    calc T ^ 12 * (9 * Real.log (h * T)) ≤ T ^ 12 * T := mul_le_mul_of_nonneg_left h_eq_hyp_32 (by positivity)
      _ = T ^ 13 := by ring
  have h_le_hyp_14232 : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have h_dvd_hyp_98 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ val_fld_2864.le h_eq_hyp_1070 8
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]; gcongr
  have h_step_hyp_27304 : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
    have h0 : 0 ≤ h * T ^ 16 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left h_ne_zero_hyp_2010 h0, h_le_hyp_14232, e]
  have h_prime_mem_hyp_6 : ∀ k : ℕ, k ≤ 16 → T ^ k ≤ h * T ^ 16 := fun k hk =>
    (pow_le_pow_right₀ val_fld_5822 hk).trans (le_mul_of_one_le_left (by positivity) h_step_hyp_26740)
  have h_le_hyp_6434 : h * T ≤ h * T ^ 16 := by
    have h2 : T ≤ T ^ 16 := le_self_pow₀ val_fld_5822 (by norm_num)
    exact mul_le_mul_of_nonneg_left h2 infPlaceFinPlaceDiscrDef.le
  have h_le_hyp_10192 : T ^ 13 ≤ h * T ^ 16 := h_prime_mem_hyp_6 13 (by norm_num)
  have h_le_hyp_9288 : 3 * T ^ 13 ≤ T ^ 1300 := by
    have h1 : 3 * T ^ 13 ≤ T ^ 14 := by
      have h3 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ T) (pow_pos val_fld_2864 13).le
      have e : T ^ 14 = T ^ 13 * T := by ring
      linarith only [h3, e]
    exact h1.trans (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h_le_hyp_416 : (6 : ℝ) ^ 50 ≤ T :=
    (pow_le_pow_left₀ (by norm_num) (by linarith : (6 : ℝ) ≤ Θ) 50).trans (h_le_hyp_1720 50 (by norm_num))
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ T ^ (1 / 50 : ℝ) := by
    have core_arithmetic_eq_lem_18972 : ((6 : ℝ) ^ 50) ^ (1 / 50 : ℝ) = 6 := by
      rw [show (1 / 50 : ℝ) = ((50 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [← core_arithmetic_eq_lem_18972]
    exact Real.rpow_le_rpow (by positivity) h_le_hyp_416 (by norm_num)
  have h_step_hyp_45116 : T ^ (-(49 / 50 : ℝ)) = T ^ (1 / 50 : ℝ) * T⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add val_fld_2864]; norm_num
  have h_le_hyp_7340 : 6 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    rw [h_step_hyp_45116]; exact mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 h_lt_hyp_388.le
  have hc0 : (0 : ℝ) ≤ (5 * m)⁻¹ := by positivity
  have hc1 : (5 * m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have abs_eq_lem_1044 : (5 * m)⁻¹ * (5 * m) = 1 := inv_mul_cancel₀ (by positivity)
  have h_le_hyp_10464 : 0 ≤ h * T ^ 16 := by positivity
  have h_le_hyp_7448 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_le_hyp_10286
  refine ⟨h_card_lt_hyp, hc1.trans (one_le_pow₀ val_fld_5822), by linarith only [h_le_hyp_6188, prop_fld_1586, h_step_hyp_26376, hT],
    by linarith only [h_le_hyp_2458, h_step_hyp_26376, hT], by linarith only [h_step_hyp_59844, h_step_hyp_26376, hT],
    by linarith only [h_eq_hyp_6942, h_le_hyp_6434, h_step_hyp_27304, h_le_hyp_10464], by linarith only [norm_le_lem_480, h_step_hyp_26376, hT],
    by linarith only [h_eq_hyp_6942, h_le_hyp_6434, h_norm_le_hyp_38, h_le_hyp_10192, h_step_hyp_27304, h_le_hyp_10464], by linarith only [norm_le_lem_480, h_le_hyp_13038, h_step_hyp_26376, hT],
    by linarith only [h_eq_hyp_6942, h_le_hyp_6434, h_norm_le_hyp_38, h_le_hyp_10192, h_step_hyp_27304, h_le_hyp_10464], ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_right hc1 (by linarith : (0 : ℝ) ≤ R')
    have h2 := mul_le_mul_of_nonneg_right hc1 (by positivity : (0 : ℝ) ≤ 1 + T⁻¹)
    have h4 : (5 * m)⁻¹ * (R' + 20 * (5 * m) * σ * (1 + Real.log (σ / T⁻¹)) + 1 + T⁻¹) =
        (5 * m)⁻¹ * R' + 20 * ((5 * m)⁻¹ * (5 * m) * (σ * (1 + Real.log (σ / T⁻¹)))) +
          (5 * m)⁻¹ * (1 + T⁻¹) := by ring
    rw [h4, abs_eq_lem_1044, one_mul]
    linarith only [h1, h2, hP, h_step_hyp_30730, h_le_hyp_13038, h_le_hyp_11370, h_le_hyp_7448]
  · have h1 := mul_le_mul_of_nonneg_right hc1 (add_nonneg h_le_hyp_5094 h_le_hyp_5094)
    have h4 : (5 * m)⁻¹ * (D + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) + (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) =
        (5 * m)⁻¹ * D + (5 * m)⁻¹ * ((T ^ 2) ^ 6 * Real.log ((h * T) ^ 9) +
          (T ^ 2) ^ 6 * Real.log ((h * T) ^ 9)) := by ring
    rw [h4]
    linarith only [h1, h_norm_le_hyp_38, h_le_hyp_9288]
  · have h1 := mul_le_mul_of_nonneg_right hc1 ho
    have h2 := mul_le_mul_of_nonneg_right hc1 h_lt_hyp_388.le
    have h4 : (5 * m)⁻¹ * (o + (2 * (5 * m) + 1) * T⁻¹ + 2 * T⁻¹) =
        (5 * m)⁻¹ * o + 2 * ((5 * m)⁻¹ * (5 * m)) * T⁻¹ + 3 * ((5 * m)⁻¹ * T⁻¹) := by ring
    rw [h4, abs_eq_lem_1044]
    linarith only [h1, h2, h_le_hyp_7340]

end CoreArithmeticNs2258

theorem log_exp_le_lem_36 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ LinearRecurrenceNs138 cs : ℕ, ∃ C c : ℕ, ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364)
    (h η ε Θ : ℝ) (m κ kl val_fld_1420 N R : ℕ) [NeZero N], ∀ hS : CoreArithmeticNs1966 ce C c B x sc h η ε Θ m κ kl val_fld_1420 N R,
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), IsInjAbsZmodLePred LinearRecurrenceNs138 𝓔 N →
    ∀ (U δ e₁ S Λ e R' D o : ℝ),
      (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) →
      S ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log 𝓔.card + Fintype.card (MatrixLinearNs1586 κ m) * Real.log N ≤ S →
      0 ≤ Λ → Λ ≤ sc.T ^ (1 / 100 : ℝ) → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R' → R' ≤ sc.T ^ (1 / 2 : ℝ) →
      0 ≤ δ → 0 ≤ e₁ → 0 ≤ e → 0 ≤ o →
      (∀ (Q : ℕ) [NeZero Q], (∃ k : ℕ, Q = 2 ^ k) → (N : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * (h * sc.T) ^ c ≤ Q → (3 * sc.n * Real.log sc.Y) ≤ Real.log Q → Real.log Q ≤ U →
        ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc Q ((coreArithmeticDef_2620 η m α.2).convex_measure_eq_lem_2594 h η),
          Le (zmodZmodDef_238 𝓔 N Q) (ConvexMeasureNs1988.smul (m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R)
            (δ * Real.sqrt (Fintype.card (MatrixLinearNs1586 κ m)))) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (LinearRecurrenceNs138 : ℝ) ^ m * ((κ : ℝ) * m) ^ LinearRecurrenceNs138 * sc.T ^ cs ≤ N →
          ((LinearRecurrenceNs138 : ℝ) / ε) ^ m * sc.T ^ cs ≤ N₁ →
          ∀ ζ : ∀ α : MatrixLinearNs1586 κ m, ZmodLogZmodStruct w sc N₁ (IsSumLePred86 hS.measurableDef_6 kl kl val_fld_1420 α), (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) →
          Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)) e₁) →
      TensorLiouvilleNs16 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) S Λ e → WittSubspaceNs42 (matrix_linear_le_lem_562 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) R' D o →
      TensorLiouvilleNs16 (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) S (Λ + 2) (e + ConvexMeasureNs1482.tendstoDef sc 9) ∧
        WittSubspaceNs42 (zmodDef_112 (w := w) 𝓔 N (coreArithmeticDef_2856 h) R) (R' + Θ ^ C) ((5 * m : ℝ)⁻¹ * D + sc.T ^ c) (o + sc.T ^ (-(49 / 50 : ℝ))) := by
  refine ⟨0, fun ce _ LinearRecurrenceNs138 cs => ⟨LinearRecurrenceNs138 + 20, 1300, ?_⟩⟩
  intro B x w sc h η ε Θ m κ kl val_fld_1420 N R _ hS 𝓔 h_step_hyp_38796 U δ e₁ S Λ e R' D o _ _ _ _ hSc h_le_hyp_6862 _ hD0 h_eq_hyp_6942 hR1 hRT _ _ he ho _ _
    hMod h_step_hyp_56674
  have hC : ((LinearRecurrenceNs138 + 20 : ℕ) : ℝ) = (LinearRecurrenceNs138 : ℝ) + 20 := by push_cast; ring
  have h_step_hyp_40896 := hS.prop_fld_1402
  rw [hC] at h_step_hyp_40896
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.m_pos
  have h_le_hyp_11622 : 1 ≤ κ := by
    have hε := hS.ε_pos
    have h_step_hyp_32868 : 1 ≤ ε⁻¹ := by rw [← one_div, le_div_iff₀ hε]; linarith [hS.card_le_lem_534]
    have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ h_step_hyp_32868
    have h2 : (1 : ℝ) ≤ κ := by rw [hS.prop_fld_498]; exact h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by exact_mod_cast h_le_hyp_11622
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h_ne_zero_hyp_96 : 0 ≤ Real.log N := Real.log_nonneg hN1
  obtain ⟨σ, hσ1, h_step_hyp_45820, h_step_hyp_57380⟩ := CoreArithmeticNs2258.log_le_lem_1100 hS.core_arithmetic_le_lem_686 h_le_hyp_2576 hS.prop_fld_1410 hm1 hS.prop_fld_2256 h_ne_zero_hyp_96 hS.exp_le_lem_612
    (Nat.cast_nonneg LinearRecurrenceNs138) (by linarith)
  have hcard : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ σ ^ 2 :=
    (CombinatoricsGraphNs608.log_card_le_lem_154 LinearRecurrenceNs138 𝓔 N hS.m_pos h_le_hyp_11622 h_step_hyp_38796).trans h_step_hyp_57380
  obtain ⟨h_card_lt_hyp, hc1, h_le_hyp_10326, h_le_hyp_668, h_le_hyp_1922, core_arithmetic_eq_lem_3242, norm_le_lem_480, has_deriv_eq_lem_62, h_le_hyp_5428, h_poly_hyp_102, h_eq_hyp_1778, h_eq_hyp_594, h_step_hyp_5326⟩ :=
    CoreArithmeticNs2258.core_arithmetic_le_of_log_lem_24 sc.ω sc.artin_galois_le_lem_1846 hS.core_arithmetic_le_lem_686 hS.prop_fld_1952 hS.prime_val_lt_lem_2.prop_fld_1688 hS.log_le_fld_6 hS.prime_val_lt_lem_2.prop_fld_1558 hm1 hS.prop_fld_2256 hσ1 h_step_hyp_45820
      hR1 hRT hD0 h_eq_hyp_6942 ho
  have h_le_hyp_4808 : Θ ^ 5 ≤ Θ ^ (LinearRecurrenceNs138 + 20) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_card_hyp_162 : Real.log (Fintype.card ↥𝓔) ≤ S := by
    rw [Fintype.card_coe]
    have : 0 ≤ (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * Real.log N := mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_96
    linarith
  haveI : Nonempty ↥𝓔 := h_step_hyp_38796.1.to_subtype
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg (by linarith [sc.artin_galois_le_lem_1846]) _
  have absDef_164 := CoreArithmeticNs2258.core_arithmetic_le_lem_596 hm1 h_le_hyp_6862 he h_sum_hyp_8
  refine ⟨?_, ?_⟩
  ·
    unfold zmodDef_112
    refine convex_measure_prop_lem_278 (convex_measure_prop_lem_350 ((5 * m : ℝ≥0)⁻¹) (convex_measure_eq_lem_7058 (convex_measure_prop_lem_1650 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
      (convex_measure_prop_of_log_card_lem_44 (5 * m : ℝ≥0) Prod.fst h_card_hyp_162 hMod)))) ?_ ?_
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using absDef_164.1
    · simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using absDef_164.2
  ·
    unfold zmodDef_112
    refine witt_subspace_prop_lem_1006 (convex_measure_prop_of_zmod_lem_308 h_card_lt_hyp ((5 * m : ℝ≥0)⁻¹) ?c1 ?matrix_linear_le_lem_238 h_poly_hyp_102
      (log_prop_lem_2 h_card_lt_hyp ?r2 has_deriv_eq_lem_62 (convex_measure_prop_lem_496 (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
        (log_prop_lem_42 h_card_lt_hyp (5 * m : ℝ≥0) ?h_step_hyp_18308 Prod.fst hσ1 h_le_hyp_1922 ?hH h_le_hyp_668 core_arithmetic_eq_lem_3242 h_step_hyp_56674)))) ?R ?D ?O
    case hH =>
      intro X hX
      open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
      exact (log_card_sum_le_lem_82 hX.1 fun ω ω' h => by simp only [h]).trans ((MatrixLinearNs1134.H hX).le.trans hcard)
    case c1 => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using hc1
    case h_step_hyp_18308 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_le_hyp_10326
    case r2 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using norm_le_lem_480
    case matrix_linear_le_lem_238 => simpa only [NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_le_hyp_5428
    case R =>
      simp only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
      exact h_eq_hyp_1778.trans (add_le_add (le_refl R') h_le_hyp_4808)
    case D => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_eq_hyp_594
    case O => simpa only [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h_step_hyp_5326

end ArtinDedekindLSeries.Base.CoreArithmeticNs1262
