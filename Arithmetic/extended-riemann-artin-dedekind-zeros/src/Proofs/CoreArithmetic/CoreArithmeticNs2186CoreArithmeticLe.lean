module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs2186

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem core_arithmetic_le_lem_3894 {Θ LinearRecurrenceNs138 m κ idealNormIdealDiscrDef_2 h_step_hyp_46574 : ℝ} (hΘ : 100 ≤ Θ) (hCs : 0 ≤ LinearRecurrenceNs138) (h_le_hyp_808 : LinearRecurrenceNs138 + 2 ≤ Θ) (hm1 : 1 ≤ m)
    (h_le_hyp_6188 : m ≤ Θ) (h_le_hyp_2576 : 1 ≤ κ) (h_le_hyp_4042 : κ ≤ Θ) (h_ne_zero_hyp_96 : 0 ≤ idealNormIdealDiscrDef_2) (h_log_ne_zero_hyp : idealNormIdealDiscrDef_2 ≤ Θ) (h_ne_zero_hyp_608 : 0 ≤ h_step_hyp_46574)
    (hl : h_step_hyp_46574 ≤ Θ ^ 2) : κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * h_step_hyp_46574) + 1 ≤ (Θ ^ 3) ^ 2 := by
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_eq_zero_hyp_18 : 0 ≤ idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * h_step_hyp_46574 := by positivity
  have h1 : (LinearRecurrenceNs138 + 2) * m ≤ Θ * Θ := mul_le_mul h_le_hyp_808 h_le_hyp_6188 (by linarith) (by linarith)
  have h2 : (LinearRecurrenceNs138 + 2) * h_step_hyp_46574 ≤ Θ * Θ ^ 2 := mul_le_mul h_le_hyp_808 hl h_ne_zero_hyp_608 (by linarith)
  have h3 : Θ ≤ Θ ^ 3 := le_self_pow₀ h_le_hyp_10286 (by norm_num)
  have e1 : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  have h4 : Θ * Θ ≤ Θ ^ 3 := by nlinarith
  have core_arithmetic_prop_lem_2620 : idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * h_step_hyp_46574 ≤ 3 * Θ ^ 3 := by linarith
  have h5 : κ * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul h_le_hyp_4042 (by linarith) (by linarith) (by linarith)
  have core_arithmetic_eq_lem_23628 : κ * (m + 1) * (idealNormIdealDiscrDef_2 + (LinearRecurrenceNs138 + 2) * m + (LinearRecurrenceNs138 + 2) * h_step_hyp_46574) ≤ Θ * (2 * Θ) * (3 * Θ ^ 3) :=
    mul_le_mul h5 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 (by positivity)
  have h7 : (1 : ℝ) ≤ Θ ^ 5 := one_le_pow₀ h_le_hyp_10286
  have h_dvd_hyp_98 : 100 * Θ ^ 5 ≤ Θ * Θ ^ 5 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e2 : Θ * (2 * Θ) * (3 * Θ ^ 3) = 6 * Θ ^ 5 := by ring
  have matrix_linear_eq_lem_9940 : (Θ ^ 3) ^ 2 = Θ * Θ ^ 5 := by ring
  linarith

theorem exp_eventually_lem_18 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (h_eq_hyp_1070 : T ≤ h) (hw : ∃ ω : ConvexMeasureNs10, (h * T) ^ 1260 ≤ ω.Λ) :
    ConvexMeasureStruct30 ((h * T) ^ 9) (T ^ 2) T⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by linarith
  have h_mem_hyp_2814 : T * T ≤ h * T := mul_le_mul_of_nonneg_right h_eq_hyp_1070 val_fld_2864.le
  have h_step_hyp_26376 : T ≤ T * T := le_mul_of_one_le_left val_fld_2864.le val_fld_5822
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * T := by linarith
  have val_fld_6406 : (10 : ℝ) ^ 10 ≤ T ^ 2 := by rw [sq]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : h * T ≤ (h * T) ^ 9 := le_self_pow₀ h_le_hyp_4734 (by norm_num)
    linarith
  · linarith
  · have h1 : T ^ 2 ≤ (h * T) ^ 2 := pow_le_pow_left₀ (by positivity) (le_trans h_step_hyp_26376 h_mem_hyp_2814) 2
    have h2 : (h * T) ^ 2 ≤ (h * T) ^ 9 := pow_le_pow_right₀ h_le_hyp_4734 (by norm_num)
    linarith
  · have h1 : (T ^ 2) ^ 8 ≤ (T * T) ^ 9 := by
      have e1 : (T ^ 2) ^ 8 = T ^ 16 := by ring
      have e2 : (T * T) ^ 9 = T ^ 18 := by ring
      rw [e1, e2]; exact pow_le_pow_right₀ val_fld_5822 (by norm_num)
    have h2 : (T * T) ^ 9 ≤ (h * T) ^ 9 := pow_le_pow_left₀ (by positivity) h_mem_hyp_2814 9
    linarith
  · rw [one_div]; exact inv_anti₀ val_fld_2864 (by rw [sq]; exact h_step_hyp_26376)
  · exact inv_le_one_of_one_le₀ val_fld_5822
  · obtain ⟨ω, hω⟩ := hw
    exact ⟨ω, by rw [← pow_mul]; exact hω⟩

theorem core_arithmetic_le_lem_2602 {T h : ℝ} (hT : 10 ^ 10 ≤ T) (h_eq_hyp_1070 : T ≤ h) : 10 * (h * T ^ 16) ≤ (h * T) ^ 9 / 10 ^ 9 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have h_dvd_hyp_98 : T ^ 8 ≤ h ^ 8 := pow_le_pow_left₀ (by linarith) h_eq_hyp_1070 8
  have h0 : 0 ≤ h * T ^ 16 := mul_nonneg (by linarith) (by positivity)
  have hA : h * T ^ 17 ≤ (h * T) ^ 9 := by
    have e1 : (h * T) ^ 9 = h * h ^ 8 * T ^ 9 := by ring
    have e2 : h * T ^ 17 = h * T ^ 8 * T ^ 9 := by ring
    rw [e1, e2]
    have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
    have := mul_le_mul_of_nonneg_left h_dvd_hyp_98 infPlaceFinPlaceDiscrDef
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have e : h * T ^ 17 = (h * T ^ 16) * T := by ring
  have hB : (h * T ^ 16) * 10 ^ 10 ≤ (h * T ^ 16) * T := mul_le_mul_of_nonneg_left hT h0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

theorem core_arithmetic_le_lem_2616 {a σ L Θ : ℝ} (hΘ : 100 ≤ Θ) (ha0 : 0 ≤ a) (ha : a ≤ 2 * Θ ^ 2) (h_le_hyp_11494 : 0 ≤ σ)
    (hσ : σ ≤ Θ ^ 3) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ 2 * Θ) : a * σ * (1 + L) ≤ Θ ^ 7 := by
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h1 : a * σ ≤ 2 * Θ ^ 2 * Θ ^ 3 := mul_le_mul ha hσ h_le_hyp_11494 (by positivity)
  have h2 : a * σ * (1 + L) ≤ 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) := mul_le_mul h1 (by linarith) (by linarith) (by positivity)
  have h3 : 100 * Θ ^ 6 ≤ Θ * Θ ^ 6 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e1 : 2 * Θ ^ 2 * Θ ^ 3 * (3 * Θ) = 6 * Θ ^ 6 := by ring
  have e2 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
  have h4 : (0 : ℝ) ≤ Θ ^ 6 := by positivity
  linarith

theorem core_arithmetic_le_lem_4846 {a o : ℝ} (ha : 1 ≤ a) (h0 : 0 ≤ o) (h1 : o ≤ 1) : (a + o + 1) ^ 2 ≤ 9 * a ^ 2 := by
  have : a + o + 1 ≤ 3 * a := by linarith
  have h2 : (a + o + 1) ^ 2 ≤ (3 * a) ^ 2 := pow_le_pow_left₀ (by linarith) this 2
  linarith [show (3 * a) ^ 2 = 9 * a ^ 2 by ring]

theorem core_arithmetic_le_lem_6734 {ϖ ArtinGaloisNs912 coreArithmeticDef_1360 Θ X R : ℝ} (hϖ : 1 ≤ ϖ) (h_le_hyp_6020 : 0 ≤ ArtinGaloisNs912) (h_norm_le_hyp_36 : ArtinGaloisNs912 ≤ Θ ^ 7) (h_le_hyp_2180 : 0 ≤ coreArithmeticDef_1360)
    (h_step_hyp_49348 : coreArithmeticDef_1360 ≤ 1) (hΘ : 100 ≤ Θ) (hX : Θ ^ 8 ≤ X) (hR : ϖ * X ≤ R) : ϖ * (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 2) + 4 ≤ R := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_le_hyp_8394 : (1 : ℝ) ≤ Θ ^ 7 := one_le_pow₀ (by linarith)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h1 : 4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 6 ≤ X := by linarith
  have h2 : ϖ * (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 6) ≤ ϖ * X := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : ϖ * (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 6) = ϖ * (4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 2) + 4 * ϖ := by ring
  linarith

theorem core_arithmetic_le_lem_3962 {T h_step_hyp_18582 ArtinGaloisNs912 coreArithmeticDef_1360 Θ : ℝ} (hT : 100 ≤ T) (h_le_hyp_1496 : h_step_hyp_18582 ≤ T) (h_norm_le_hyp_36 : ArtinGaloisNs912 ≤ Θ ^ 7) (h_step_hyp_49348 : coreArithmeticDef_1360 ≤ 1)
    (h_le_hyp_6736 : Θ ^ 8 ≤ T) (hΘ : 100 ≤ Θ) : h_step_hyp_18582 + 4 * ArtinGaloisNs912 + 4 * coreArithmeticDef_1360 + 10 ≤ T ^ 2 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h2 : 100 * T ≤ T * T := mul_le_mul_of_nonneg_right hT (by linarith)
  rw [sq]; linarith

theorem core_arithmetic_le_lem_6180 {MatrixLinearNs2538 CombinatoricsGraphNs140 V PolynomialRingsNs756 ArtinGaloisNs2390 T h S : ℝ} (h_le_hyp_5062 : 0 ≤ MatrixLinearNs2538) (h_le_hyp_12354 : MatrixLinearNs2538 ≤ T) (hDz : CombinatoricsGraphNs140 ≤ T ^ 14)
    (hV : V ≤ 9 * (h * T ^ 14)) (h_step_hyp_27298 : PolynomialRingsNs756 ≤ T ^ 2) (h_norm_le_hyp_38 : ArtinGaloisNs2390 ≤ T ^ 13) (hT : 100 ≤ T) (hh : 1 ≤ h)
    (h0 : 0 ≤ 10 * CombinatoricsGraphNs140 + V + PolynomialRingsNs756 + ArtinGaloisNs2390) (hS : 10 * (h * T ^ 16) ≤ S) : MatrixLinearNs2538 * (10 * CombinatoricsGraphNs140 + V + PolynomialRingsNs756 + ArtinGaloisNs2390) ≤ S := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have a1 : T ^ 14 ≤ h * T ^ 14 := le_mul_of_one_le_left (by positivity) hh
  have a2 : T ^ 2 ≤ T ^ 14 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have a3 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have core_arithmetic_prop_lem_2620 : 10 * CombinatoricsGraphNs140 + V + PolynomialRingsNs756 + ArtinGaloisNs2390 ≤ 21 * (h * T ^ 14) := by linarith
  have h1 : MatrixLinearNs2538 * (10 * CombinatoricsGraphNs140 + V + PolynomialRingsNs756 + ArtinGaloisNs2390) ≤ T * (21 * (h * T ^ 14)) := mul_le_mul h_le_hyp_12354 core_arithmetic_prop_lem_2620 h0 (by linarith)
  have h2 : 0 ≤ h * T ^ 15 := by positivity
  have h3 : 100 * (h * T ^ 15) ≤ T * (h * T ^ 15) := mul_le_mul_of_nonneg_right hT h2
  have e1 : T * (21 * (h * T ^ 14)) = 21 * (h * T ^ 15) := by ring
  have e2 : T * (h * T ^ 15) = h * T ^ 16 := by ring
  linarith

theorem core_arithmetic_le_lem_5544 {Θ X Y Z R' : ℝ} (hΘ : 100 ≤ Θ) (hX1 : 1 ≤ X) (hR : R' ≤ X) (hY : Y ≤ 3 * Θ)
    (IsConvexMeasureExistsPred82 : Z ≤ Θ ^ 7) : 3 * R' + Y + Z + 1 ≤ X * Θ ^ 8 := by
  have h7 : 100 * Θ ^ 7 ≤ Θ * Θ ^ 7 := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_le_hyp_8394 : Θ ≤ Θ ^ 7 := le_self_pow₀ (by linarith) (by norm_num)
  have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
  have h_dvd_hyp_98 : 4 + 3 * Θ + Θ ^ 7 ≤ Θ ^ 8 := by linarith
  have h_eq_hyp_32 : X * (4 + 3 * Θ + Θ ^ 7) ≤ X * Θ ^ 8 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 (by linarith)
  have h_step_hyp_48100 : 1 * (1 + 3 * Θ + Θ ^ 7) ≤ X * (1 + 3 * Θ + Θ ^ 7) :=
    mul_le_mul_of_nonneg_right hX1 (by positivity)
  nlinarith

theorem polynomial_rings_prop_lem_648 {CombinatoricsGraphNs140 MatrixLinearNs2538 A B PolynomialRingsNs756 ArtinGaloisNs2390 T sumDef_210 Θ : ℝ} (hDz : CombinatoricsGraphNs140 ≤ T ^ 14) (hP : MatrixLinearNs2538 * A ≤ B)
    (hX1 : MatrixLinearNs2538 * PolynomialRingsNs756 ≤ Θ * T ^ 2) (hX2 : MatrixLinearNs2538 * ArtinGaloisNs2390 ≤ Θ * T ^ 13) (h_norm_le_hyp_38 : ArtinGaloisNs2390 ≤ T ^ 13) (prop_fld_1586 : Θ ≤ T)
    (hT : 100 ≤ T) (h_mem_hyp_1064 : T ^ 15 ≤ sumDef_210) : 10 * CombinatoricsGraphNs140 + MatrixLinearNs2538 * (A + PolynomialRingsNs756 + ArtinGaloisNs2390) + ArtinGaloisNs2390 ≤ B + sumDef_210 := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have a1 : Θ * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right prop_fld_1586 (by positivity)
  have a2 : Θ * T ^ 13 ≤ T * T ^ 13 := mul_le_mul_of_nonneg_right prop_fld_1586 (by positivity)
  have e1 : T * T ^ 2 = T ^ 3 := by ring
  have e2 : T * T ^ 13 = T ^ 14 := by ring
  have a3 : T ^ 3 ≤ T ^ 14 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have polynomial_rings_le_lem_1128 : T ^ 13 ≤ T ^ 14 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have polynomial_rings_le_lem_1056 : 100 * T ^ 14 ≤ T * T ^ 14 := mul_le_mul_of_nonneg_right hT (by positivity)
  have matrix_linear_eq_lem_9940 : T * T ^ 14 = T ^ 15 := by ring
  have matrix_linear_eq_lem_662 : MatrixLinearNs2538 * (A + PolynomialRingsNs756 + ArtinGaloisNs2390) = MatrixLinearNs2538 * A + MatrixLinearNs2538 * PolynomialRingsNs756 + MatrixLinearNs2538 * ArtinGaloisNs2390 := by ring
  have polynomial_rings_exists_lem_148 : (0 : ℝ) ≤ T ^ 14 := by positivity
  linarith

theorem norm_sum_le_of_card_lem_4 {Θ T MatrixLinearNs2538 MatrixLinearNs730 m ϖ : ℝ} (hΘ : 100 ≤ Θ) (val_fld_2864 : 0 < T) (prop_fld_1586 : (Θ ^ 4) ^ 50 ≤ T) (h_le_hyp_5062 : 0 ≤ MatrixLinearNs2538)
    (h_eq_hyp_7768 : MatrixLinearNs2538 ≤ Θ) (h_le_hyp_6188 : m ≤ Θ) (h_le_hyp_8794 : 0 ≤ MatrixLinearNs730 * (m + 1)) (prop_fld_2190 : MatrixLinearNs730 * (m + 1) ≤ Θ * (2 * Θ))
    (h_ne_zero_hyp_1776 : 0 < ϖ) (hϖ : T ≤ 3 * ϖ) :
    MatrixLinearNs2538 * (MatrixLinearNs730 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) + (2 * (5 * m) + 3) * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
  have h_lt_hyp_388 : 0 < T⁻¹ := inv_pos.mpr val_fld_2864
  have h_le_hyp_1986 : 1 / ϖ ≤ 3 * T⁻¹ := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ h_ne_zero_hyp_1776 val_fld_2864]; linarith
  have h_ne_zero_hyp_1368 : 0 ≤ MatrixLinearNs730 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ := by
    have : 0 ≤ 1 / ϖ := by positivity
    have : 0 ≤ MatrixLinearNs730 * (m + 1) * T⁻¹ := mul_nonneg h_le_hyp_8794 h_lt_hyp_388.le
    linarith
  have h_step_hyp_49348 : MatrixLinearNs730 * (m + 1) * T⁻¹ ≤ Θ * (2 * Θ) * T⁻¹ := mul_le_mul_of_nonneg_right prop_fld_2190 h_lt_hyp_388.le
  have hA : MatrixLinearNs730 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ ≤ (Θ * (2 * Θ) + 4) * T⁻¹ := by
    have e : (Θ * (2 * Θ) + 4) * T⁻¹ = Θ * (2 * Θ) * T⁻¹ + 4 * T⁻¹ := by ring
    linarith
  have h1 : MatrixLinearNs2538 * (MatrixLinearNs730 * (m + 1) * T⁻¹ + T⁻¹ + 1 / ϖ) ≤ Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) :=
    mul_le_mul h_eq_hyp_7768 hA h_ne_zero_hyp_1368 (by linarith)
  have h2 : (2 * (5 * m) + 3) * T⁻¹ ≤ (10 * Θ + 3) * T⁻¹ := mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_388.le
  have h3 : Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3) ≤ Θ ^ 4 := by
    have mvpoly_poly_eq_lem_1986 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by positivity)
    have polynomial_rings_eq_lem_4406 : Θ ≤ Θ ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have e1 : Θ * (Θ * (2 * Θ) + 4) = 2 * Θ ^ 3 + 4 * Θ := by ring
    have e2 : Θ * Θ ^ 3 = Θ ^ 4 := by ring
    linarith
  have h4 : (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ ≤ Θ ^ 4 * T⁻¹ :=
    mul_le_mul_of_nonneg_right h3 h_lt_hyp_388.le
  have hrp : Θ ^ 4 * T⁻¹ ≤ T ^ (-(49 / 50 : ℝ)) := by
    have val_fld_5822 : Θ ^ 4 ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) :=
      calc Θ ^ 4 = ((Θ ^ 4) ^ 50) ^ (((50 : ℕ) : ℝ)⁻¹) :=
            (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
        _ ≤ T ^ (((50 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) prop_fld_1586 (by positivity)
    have h2' : T ^ (((50 : ℕ) : ℝ)⁻¹) * T⁻¹ = T ^ (-(49 / 50 : ℝ)) := by
      rw [← Real.rpow_neg_one T, ← Real.rpow_add val_fld_2864]; norm_num
    rw [← h2']; exact mul_le_mul_of_nonneg_right val_fld_5822 h_lt_hyp_388.le
  have e : Θ * ((Θ * (2 * Θ) + 4) * T⁻¹) + (10 * Θ + 3) * T⁻¹ =
      (Θ * (Θ * (2 * Θ) + 4) + (10 * Θ + 3)) * T⁻¹ := by ring
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs2186
