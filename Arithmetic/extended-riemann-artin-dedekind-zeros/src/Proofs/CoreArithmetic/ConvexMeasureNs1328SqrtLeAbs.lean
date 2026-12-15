module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs1328

theorem sqrt_le_of_abs_lem {x a₄ ρ T B c c' L R : ℝ} (hx : 10000 ≤ x) (hB : 100 * |B| ≤ x) (val_fld_5822 : 1 ≤ T)
    (hX1 : 1 ≤ x ^ a₄) (hρ : ρ ≤ x ^ a₄) (hc1 : 1 ≤ c) (hc : c ≤ x ^ a₄ * (2 * x)) (h_step_hyp_16896 : 1 ≤ c')
    (hc' : c' ≤ x ^ a₄ * x) (h_le_hyp_4022 : 0 ≤ L) (hL : L ≤ |B| * x) (hR : x ^ (3 * a₄ + 10) ≤ R) :
    ρ * Real.sqrt c + 1 / T + 100 * Real.sqrt (c' * x ^ 4) * L ≤ R := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have hB0 := abs_nonneg B
  have hsq : ∀ y : ℝ, 1 ≤ y → Real.sqrt y ≤ y := fun y hy =>
    (Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y); linarith)).trans
      (Real.sqrt_sq (by linarith)).le
  have h_le_hyp_8760 : x ^ (3 * a₄ + 10) = (x ^ a₄) ^ 3 * x ^ 10 := by
    rw [Real.rpow_add hxpos, show (3 : ℝ) * a₄ = a₄ * ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast hxpos.le, show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h_le_hyp_8760] at hR
  have h_lt_hyp_894 : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have e1 : ρ * Real.sqrt c ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by
    rcases h_lt_hyp_894 with h_lt_hyp_894 | h_lt_hyp_894
    · exact mul_le_mul hρ ((hsq _ hc1).trans hc) (Real.sqrt_nonneg _) (by positivity)
    · have : ρ * Real.sqrt c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h_lt_hyp_894.le (Real.sqrt_nonneg _)
      have : 0 ≤ x ^ a₄ * (x ^ a₄ * (2 * x)) := by positivity
      linarith
  have det_eq_lem_132 : (1 : ℝ) ≤ c' * x ^ 4 := one_le_mul_of_one_le_of_one_le h_step_hyp_16896 (one_le_pow₀ hx1)
  have e2 : Real.sqrt (c' * x ^ 4) ≤ x ^ a₄ * x * x ^ 4 :=
    (hsq _ det_eq_lem_132).trans (mul_le_mul_of_nonneg_right hc' (by positivity))
  have matrix_linear_eq_lem_9940 : 100 * Real.sqrt (c' * x ^ 4) * L ≤ 100 * (x ^ a₄ * x * x ^ 4) * (|B| * x) :=
    mul_le_mul (by linarith) hL h_le_hyp_4022 (by positivity)
  have matrix_linear_eq_lem_662 : 100 * |B| * (x ^ a₄ * x ^ 6) ≤ x * (x ^ a₄ * x ^ 6) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  have matrix_linear_eq_lem_8308 : 1 / T ≤ 1 := (div_le_one val_fld_2864).mpr val_fld_5822
  have hX2 : (x ^ a₄) ^ 2 ≤ (x ^ a₄) ^ 3 := pow_le_pow_right₀ hX1 (by norm_num)
  have h_step_hyp_30444 : x ^ a₄ ≤ (x ^ a₄) ^ 3 := by simpa using pow_le_pow_right₀ hX1 (by norm_num : 1 ≤ 3)
  have h13 : (1 : ℝ) ≤ (x ^ a₄) ^ 3 := one_le_pow₀ hX1
  have f1 := mul_le_mul_of_nonneg_right hX2 (by positivity : (0 : ℝ) ≤ 2 * x)
  have f2 := mul_le_mul_of_nonneg_right h_step_hyp_30444 (by positivity : (0 : ℝ) ≤ x ^ 7)
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right h13 (by positivity : (0 : ℝ) ≤ x)
  have g1 : 3 * x ≤ x ^ 2 := by nlinarith
  have g2 : 2 * x ^ 9 ≤ x ^ 10 := by nlinarith [pow_nonneg hxpos.le 9]
  have h_step_hyp_48100 : 3 * x + x ^ 7 ≤ x ^ 10 := by
    linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 9 by norm_num), pow_le_pow_right₀ hx1 (show 7 ≤ 9 by norm_num)]
  have linear_recurrence_eq_lem_836 := mul_le_mul_of_nonneg_left h_step_hyp_48100 (by positivity : (0 : ℝ) ≤ (x ^ a₄) ^ 3)
  linarith

theorem sqrt_prop_lem_6 {x A ε o T Φ F c c' w matrix_linear_le_lem_2040 : ℝ} (MatrixLinearNs2194 a : ℕ) (hx : 10000 ≤ x) (val_fld_5822 : 1 ≤ T)
    (hw : x ^ (MatrixLinearNs2194 + a + 6) ≤ w) (h_mem_hyp_3222 : w ≤ T) (core_arithmetic_exists_lem_718 : w ≤ Real.sqrt T) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ x ^ (-(A + 1)))
    (hA : A ≤ MatrixLinearNs2194) (ho : o ≤ w⁻¹) (h_le_hyp_1830 : matrix_linear_le_lem_2040 = w⁻¹) (h_le_hyp_2018 : 1 ≤ Φ) (h_mem_hyp_982 : Φ ≤ x ^ a * x) (hF : F ≤ Φ)
    (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + matrix_linear_le_lem_2040 + matrix_linear_le_lem_2040 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < w := lt_of_lt_of_le (pow_pos hxpos _) hw
  have h_le_hyp_1882 : 0 ≤ w⁻¹ := by positivity
  have h_le_hyp_3612 : 0 < Real.sqrt T := Real.sqrt_pos.mpr val_fld_2864
  have h_diff_hyp : 0 < x ^ (-A) := Real.rpow_pos_of_pos hxpos _
  have h_step_hyp_42240 : (x ^ MatrixLinearNs2194)⁻¹ ≤ x ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hxpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hA)
  have h_le_hyp_15358 : ε ≤ x ^ (-A) / x := by
    refine prop_fld_734.trans (le_of_eq ?_)
    rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hxpos, Real.rpow_one]
  have h_eq_hyp_4880 : c / c' ≤ 4 := by
    rw [div_le_iff₀ hc']
    exact hcc
  have hsr : Real.sqrt (c / c') ≤ 2 := by
    calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h_eq_hyp_4880
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hε₁ : ε * Real.sqrt (c / c') + matrix_linear_le_lem_2040 + matrix_linear_le_lem_2040 ≤ x ^ (-A) / 4 + 2 * w⁻¹ := by
    have h1 := mul_le_mul h_le_hyp_15358 hsr (Real.sqrt_nonneg _) (by positivity)
    have h2 : x ^ (-A) / x * 2 ≤ x ^ (-A) / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hxpos (by norm_num)]
      have := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x by linarith) h_diff_hyp.le
      linarith
    rw [h_le_hyp_1830]
    linarith
  have h_eq_hyp_5880 : 1 / T ≤ w⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hw0 h_mem_hyp_3222
  have h_le_hyp_9538 : F / Real.sqrt T ≤ Φ * w⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul hF (inv_anti₀ hw0 core_arithmetic_exists_lem_718) (by positivity) (by linarith)
  have h_mem_hyp_2332 : 2 * Φ / T ≤ 2 * Φ * w⁻¹ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_eq_hyp_5880 (by linarith)
  have h_eq_hyp_322 : 26 * Φ * x ^ MatrixLinearNs2194 ≤ w := by
    refine le_trans ?_ hw
    rw [pow_add, pow_add]
    have h_step_hyp_31432 : 26 * x ≤ x ^ 6 := by
      have h2 : 26 * x ≤ x ^ 2 := by nlinarith
      linarith [pow_le_pow_right₀ hx1 (show 2 ≤ 6 by norm_num)]
    have h1 : 26 * Φ ≤ x ^ a * x ^ 6 := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_31432 (by positivity : (0 : ℝ) ≤ x ^ a)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ x ^ MatrixLinearNs2194)
    linarith
  have h_le_hyp_7710 : 13 * Φ * w⁻¹ ≤ x ^ (-A) / 2 := by
    have hxA : 0 < x ^ MatrixLinearNs2194 := by positivity
    have h1 : 13 * Φ * w⁻¹ ≤ (x ^ MatrixLinearNs2194)⁻¹ / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h2 : (x ^ MatrixLinearNs2194)⁻¹ / 2 * (26 * Φ * x ^ MatrixLinearNs2194) ≤ (x ^ MatrixLinearNs2194)⁻¹ / 2 * w :=
        mul_le_mul_of_nonneg_left h_eq_hyp_322 (by positivity)
      have h3 : (x ^ MatrixLinearNs2194)⁻¹ / 2 * (26 * Φ * x ^ MatrixLinearNs2194) = 13 * Φ := by
        field_simp
        ring
      linarith
    linarith
  have h_eq_hyp_5960 : (1 : ℝ) ≤ Real.sqrt Φ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h_le_hyp_2018
  have hsum : ε * Real.sqrt (c / c') + matrix_linear_le_lem_2040 + matrix_linear_le_lem_2040 + F / Real.sqrt T ≤ x ^ (-A) / 4 + 2 * w⁻¹ + Φ * w⁻¹ := by
    linarith
  have g1 := mul_le_mul_of_nonneg_right hsum (by positivity : (0 : ℝ) ≤ Real.sqrt Φ)
  have g2 : o + 2 * (1 / T) + 5 * (1 / T) ≤ 8 * w⁻¹ * Real.sqrt Φ := by
    have := le_mul_of_one_le_right h_le_hyp_1882 h_eq_hyp_5960
    linarith
  have coreArithmeticDef_2204 : 2 * Φ * w⁻¹ ≤ 2 * Φ * w⁻¹ * Real.sqrt Φ := le_mul_of_one_le_right (by positivity) h_eq_hyp_5960
  have artin_galois_eq_lem_10278 : (x ^ (-A) / 4 + 13 * Φ * w⁻¹) * Real.sqrt Φ ≤ x ^ (-A) * Real.sqrt Φ :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have artin_galois_eq_lem_1364 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_2018 h_le_hyp_1882) (Real.sqrt_nonneg Φ)
  linarith

theorem core_arithmetic_prop_lem_2804 {H T : ℝ} {ω : AnalyticZeroFree.ConvexMeasureNs10} (hT : 10 ^ 12 ≤ T) (hH : T ^ 3 ≤ H) (hΛ : (H * T) ^ 280 ≤ ω.Λ) :
    ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureStruct30 ((H * T) ^ 2) T (1 / T) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have h_le_hyp_1782 : 1 ≤ H := le_trans (one_le_pow₀ val_fld_5822) hH
  have h_le_hyp_2872 : T ≤ H * T := le_mul_of_one_le_left val_fld_2864.le h_le_hyp_1782
  have h_le_hyp_9742 : 1 ≤ H * T := val_fld_5822.trans h_le_hyp_2872
  have h_le_hyp_6714 : H * T ≤ (H * T) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_le_hyp_9742 (by linarith : (0 : ℝ) ≤ H * T)
    linarith
  refine ⟨le_trans (by norm_num) (hT.trans (h_le_hyp_2872.trans h_le_hyp_6714)), le_trans (by norm_num) hT, h_le_hyp_2872.trans h_le_hyp_6714, ?_,
    le_rfl, (div_le_one val_fld_2864).mpr val_fld_5822, ⟨ω, ?_⟩⟩
  · calc T ^ 8 = (T ^ 3) ^ 2 * T ^ 2 := by ring
      _ ≤ H ^ 2 * T ^ 2 := by gcongr
      _ = (H * T) ^ 2 := by ring
  · calc ((H * T) ^ 2) ^ 140 = (H * T) ^ 280 := by ring
      _ ≤ ω.Λ := hΛ

theorem core_arithmetic_le_lem_3420 {x T : ℝ} (hx1 : 1 ≤ x) (val_fld_2864 : 0 < T) (k n : ℕ) (hn : n ≠ 0) (h : x ^ (k * n) ≤ T) :
    x ^ k ≤ T ^ ((n : ℝ)⁻¹) := by
  have h1 : (x ^ k) ^ n ≤ (T ^ ((n : ℝ)⁻¹)) ^ n := by
    rw [← pow_mul, Real.rpow_inv_natCast_pow val_fld_2864.le hn]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hn).mp h1

theorem core_arithmetic_le_lem_1460 {T : ℝ} (val_fld_2864 : 0 < T) (hu : 4 ≤ T ^ (1 / 1000 : ℝ)) : 3 * T ^ (1 / 1000 : ℝ) ≤ T := by
  have h_eq_hyp_1932 : (T ^ (1 / 1000 : ℝ)) ^ 1000 = T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have h2 : (T ^ (1 / 1000 : ℝ)) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  rw [h_eq_hyp_1932] at h2
  have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ T ^ (1 / 1000 : ℝ) by linarith)
    (by linarith : (0 : ℝ) ≤ T ^ (1 / 1000 : ℝ))
  nlinarith

theorem sqrt_prop_lem_8 {x A ε o T Φ F c c' matrix_linear_le_lem_2040 : ℝ} (MatrixLinearNs2194 a : ℕ) (hx : 10000 ≤ x) (val_fld_5822 : 1 ≤ T)
    (hw : x ^ (MatrixLinearNs2194 + a + 6) ≤ T ^ (1 / 243 : ℝ)) (hε0 : 0 ≤ ε) (prop_fld_734 : ε ≤ x ^ (-(A + 1))) (hA : A ≤ MatrixLinearNs2194)
    (ho : o ≤ T ^ (-(1 / 2 : ℝ))) (h_le_hyp_1830 : matrix_linear_le_lem_2040 = T ^ (-((1 / 3 : ℝ) ^ 5))) (h_le_hyp_2018 : 1 ≤ Φ) (h_mem_hyp_982 : Φ ≤ x ^ a * x)
    (hF : F ≤ Φ) (hc' : 0 < c') (hcc : c ≤ 4 * c') :
    o + 2 * (1 / T) + 5 * (1 / T) + (ε * Real.sqrt (c / c') + matrix_linear_le_lem_2040 + matrix_linear_le_lem_2040 + F / Real.sqrt T) * Real.sqrt Φ +
      2 * Φ / T ≤ x ^ (-A) * Real.sqrt Φ := by
  have val_fld_2864 : (0 : ℝ) < T := by linarith
  have hw0 : 0 < T ^ (1 / 243 : ℝ) := by positivity
  have h_mem_hyp_3222 : T ^ (1 / 243 : ℝ) ≤ T := by
    calc T ^ (1 / 243 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one _
  have core_arithmetic_exists_lem_718 : T ^ (1 / 243 : ℝ) ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_14966 : matrix_linear_le_lem_2040 = (T ^ (1 / 243 : ℝ))⁻¹ := by
    rw [h_le_hyp_1830, show ((1 / 3 : ℝ) ^ 5) = 1 / 243 by norm_num, Real.rpow_neg val_fld_2864.le]
  have ho' : o ≤ (T ^ (1 / 243 : ℝ))⁻¹ := by
    refine ho.trans ?_
    rw [Real.rpow_neg val_fld_2864.le]
    exact inv_anti₀ hw0 core_arithmetic_exists_lem_718
  refine sqrt_prop_lem_6 MatrixLinearNs2194 a hx val_fld_5822 hw h_mem_hyp_3222 ?_ hε0 prop_fld_734 hA ho' h_le_hyp_14966 h_le_hyp_2018 h_mem_hyp_982 hF hc' hcc
  rw [Real.sqrt_eq_rpow]
  exact core_arithmetic_exists_lem_718

end ArtinDedekindLSeries.ConvexMeasureNs1532.ConvexMeasureNs1328
