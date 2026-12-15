module

public import Proofs.CoreArithmetic.CoreArithmeticNs470SqrtLe26

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470

theorem core_arithmetic_prop_lem_144 {k : ℕ} (hk : 1 ≤ k) {c cN : ℕ} {t h η ϖ ε matrix_linear_le_lem_2040 Θ M m S S' η' CoreArithmeticNs3758 A h_step_hyp_5024 a : ℝ}
    (ht : 0 < t) (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hhk : 16 * h ≤ k * t) (h_ne_zero_hyp_1776 : 0 ≤ ϖ) (h_step_hyp_49914 : ϖ ≤ 1) (hε0 : 0 ≤ ε)
    (prop_fld_734 : ε ≤ 1) (h_le_hyp_1000 : 0 ≤ matrix_linear_le_lem_2040) (h_le_hyp_5696 : matrix_linear_le_lem_2040 ≤ 1) (h_lt_hyp_260 : 0 < η) (h_le_hyp_6070 : η ≤ 1) (h_le_hyp_10286 : 1 ≤ Θ)
    (h_eq_hyp_6070 : 10 ^ 8 * Θ ^ (cN + 1) ≤ Θ ^ c) (hM1 : 1 ≤ M) (h_le_hyp_6188 : m ≤ Θ) (hA1 : 1 / 2 ≤ A) (h_ne_zero_hyp_420 : 0 ≤ h_step_hyp_5024)
    (polynomial_rings_lt_lem_106 : 1 ≤ a) (matrix_linear_eq_lem_2406 : a ≤ 2) (val_fld_128 : 0 ≤ η')
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : k * t * (Real.sqrt S' - (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) *
      Real.sqrt M) ≤ η')
    (h_subset_hyp_210 : CoreArithmeticNs3758 ≤ (k * (t * (Real.sqrt S + (ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M)) - η') * η' +
      (k * (t * (Real.sqrt S + (ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M)) - η') ^ 2 / (2 * k))
    (complex_analytic_lt_lem_12 : 3 / 4 * Real.sqrt S ≤ Real.sqrt S') (hle : Real.sqrt S' ≤ Real.sqrt S) (h_step_hyp_57186 : S ≤ m * M)
    (h_step_hyp_9926 : k * t * (S - S') / 2 ≤ A * h * h_step_hyp_5024 + 2 * h * η * M) :
    Real.log a * CoreArithmeticNs3758 ≤ k * t * (A * h * h_step_hyp_5024 * Real.log a) +
      k * t * (M * Θ ^ c * (k * t * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040))) / 2 := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_976 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_sqrt_le_hyp_70 : ϖ ≤ Real.sqrt ϖ := sqrt_le_lem_26 h_ne_zero_hyp_1776 h_step_hyp_49914
  have primeSpectrumIdealDef_6 : matrix_linear_le_lem_2040 ≤ Real.sqrt matrix_linear_le_lem_2040 := sqrt_le_lem_26 h_le_hyp_1000 h_le_hyp_5696
  have h_le_hyp_514 : η ≤ η ^ (1 / 4 : ℝ) := by
    have e := Real.rpow_le_rpow_of_exponent_ge h_lt_hyp_260 h_le_hyp_6070 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at e
  have h_le_hyp_14512 : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg h_lt_hyp_260.le _
  have h_eq_hyp_8338 := Real.sqrt_nonneg ϖ
  have hso := Real.sqrt_nonneg matrix_linear_le_lem_2040
  set E := ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040 with h_step_hyp_57566
  have h_step_hyp_4904 : 0 ≤ E := by rw [h_step_hyp_57566]; linarith
  have prop_fld_1538 : (0 : ℝ) ≤ M := by linarith
  have h_sqrt_card_eq_hyp_2 := Real.sqrt_nonneg M
  have h_le_hyp_6800 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt prop_fld_1538
  have h_le_hyp_5676 : 0 ≤ (ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M := mul_nonneg (by linarith) h_sqrt_card_eq_hyp_2
  have h_le_hyp_13896 : (1 : ℝ) ≤ Θ ^ cN := one_le_pow₀ h_le_hyp_10286
  have h_le_hyp_12058 : 0 ≤ (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) * Real.sqrt M := by
    apply mul_nonneg _ h_sqrt_card_eq_hyp_2
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Θ ^ cN)
      (by linarith : 0 ≤ Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)
    linarith
  have h_ne_zero_hyp_604 : 0 ≤ A * h * h_step_hyp_5024 + 2 * h * η * M := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ A) infPlaceFinPlaceDiscrDef) h_ne_zero_hyp_420
    have := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) infPlaceFinPlaceDiscrDef) h_lt_hyp_260.le) prop_fld_1538
    linarith
  have h_eq_hyp_738 := sqrt_le_lem_86 hk ht.le h_le_hyp_5676 h_le_hyp_12058 val_fld_128 polynomial_rings_le_of_mvpoly_poly_lem_152 h_subset_hyp_210 complex_analytic_lt_lem_12 hle h_step_hyp_9926 h_ne_zero_hyp_604
  have h_le_hyp_13786 : Real.sqrt S ≤ Θ * Real.sqrt M := by
    have e1 : Real.sqrt S ≤ Real.sqrt (Θ * M) :=
      Real.sqrt_le_sqrt (le_trans h_step_hyp_57186 (mul_le_mul_of_nonneg_right h_le_hyp_6188 prop_fld_1538))
    rw [Real.sqrt_mul h_le_hyp_6660.le] at e1
    exact le_trans e1 (mul_le_mul_of_nonneg_right (sqrt_le_lem_156 h_le_hyp_10286) h_sqrt_card_eq_hyp_2)
  have h_step_hyp_44968 : (ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) * Real.sqrt M ≤
      3 * Θ ^ cN * Real.sqrt M * E := by
    have core_arithmetic_le_lem_4728 : Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040) ≤ Θ ^ cN * E :=
      mul_le_mul_of_nonneg_left (by rw [h_step_hyp_57566]; linarith) (by linarith)
    have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_right h_le_hyp_13896 h_step_hyp_4904
    have core_arithmetic_le_lem_3670 : ε + 2 * ϖ + matrix_linear_le_lem_2040 + ε ≤ 2 * E := by rw [h_step_hyp_57566]; linarith
    have core_arithmetic_le_lem_3792 : ε + 2 * ϖ + matrix_linear_le_lem_2040 + (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) ≤
        3 * Θ ^ cN * E := by linarith
    have core_arithmetic_le_lem_5312 := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_3792 h_sqrt_card_eq_hyp_2
    linarith
  have h_sqrt_le_hyp_10 : ((ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M) ^ 2 ≤ 8 * (E * M) := by
    have e : ((ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M) ^ 2 = (ε + 2 * ϖ + matrix_linear_le_lem_2040) ^ 2 * M := by
      rw [mul_pow, Real.sq_sqrt prop_fld_1538]
    rw [e]
    have i0 : 0 ≤ ε + 2 * ϖ + matrix_linear_le_lem_2040 := by linarith
    have core_arithmetic_le_lem_4728 : ε + 2 * ϖ + matrix_linear_le_lem_2040 ≤ 4 := by linarith
    have core_arithmetic_le_lem_2850 : ε + 2 * ϖ + matrix_linear_le_lem_2040 ≤ 2 * E := by rw [h_step_hyp_57566]; linarith
    have core_arithmetic_le_lem_3670 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4728 i0
    have core_arithmetic_le_lem_3792 : (ε + 2 * ϖ + matrix_linear_le_lem_2040) ^ 2 ≤ 8 * E := by linarith
    have core_arithmetic_le_lem_5312 := mul_le_mul_of_nonneg_right core_arithmetic_le_lem_3792 prop_fld_1538
    linarith
  have hG : Real.sqrt S * ((ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) * Real.sqrt M) +
      ((ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M) ^ 2 / 2 ≤ 7 * Θ ^ (cN + 1) * (M * E) := by
    have core_arithmetic_le_lem_4728 := mul_le_mul h_le_hyp_13786 h_step_hyp_44968 (add_nonneg h_le_hyp_5676 h_le_hyp_12058) (mul_nonneg h_le_hyp_6660.le h_sqrt_card_eq_hyp_2)
    have e1 : Θ * Real.sqrt M * (3 * Θ ^ cN * Real.sqrt M * E) = 3 * Θ ^ (cN + 1) * (M * E) := by
      calc _ = 3 * (Θ ^ cN * Θ) * (Real.sqrt M * Real.sqrt M) * E := by ring
        _ = _ := by rw [h_le_hyp_6800, ← pow_succ]; ring
    have core_arithmetic_le_lem_2850 := mul_le_mul_of_nonneg_right (one_le_pow₀ h_le_hyp_10286 : (1 : ℝ) ≤ Θ ^ (cN + 1)) (mul_nonneg prop_fld_1538 h_step_hyp_4904)
    linarith
  have ha0 : (0 : ℝ) < a := by linarith
  have h_ne_zero_hyp_586 : 0 ≤ Real.log a := Real.log_nonneg polynomial_rings_lt_lem_106
  have h_log_le_hyp_548 : Real.log a ≤ 1 := by
    have e1 := Real.log_le_sub_one_of_pos ha0
    linarith
  generalize h_eq_hyp_7670 : Real.sqrt S * ((ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M +
      (ε + Θ ^ cN * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt matrix_linear_le_lem_2040)) * Real.sqrt M) +
      ((ε + 2 * ϖ + matrix_linear_le_lem_2040) * Real.sqrt M) ^ 2 / 2 = G at h_eq_hyp_738 hG
  have h_ne_zero_hyp_1506 : 0 ≤ G := by
    rw [← h_eq_hyp_7670]
    exact add_nonneg (mul_nonneg (Real.sqrt_nonneg S) (add_nonneg h_le_hyp_5676 h_le_hyp_12058)) (div_nonneg (sq_nonneg _) (by norm_num))
  have h_le_hyp_11922 : 0 ≤ ((k : ℝ) * t) ^ 2 := sq_nonneg _
  have s1 := mul_le_mul_of_nonneg_left h_eq_hyp_738 h_ne_zero_hyp_586
  have h_le_hyp_13398 : 0 ≤ 2 * h * η * M := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) infPlaceFinPlaceDiscrDef) h_lt_hyp_260.le) prop_fld_1538
  have s2 : Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) ≤
      k * t * (2 * h * η * M) + (k * t) ^ 2 * G :=
    mul_le_of_le_one_left (add_nonneg (mul_nonneg h_lt_hyp_976.le h_le_hyp_13398) (mul_nonneg h_le_hyp_11922 h_ne_zero_hyp_1506)) h_log_le_hyp_548
  have e1 : Real.log a * (k * t * (A * h * h_step_hyp_5024 + 2 * h * η * M) + (k * t) ^ 2 * G) =
      k * t * (A * h * h_step_hyp_5024 * Real.log a) + Real.log a * (k * t * (2 * h * η * M) + (k * t) ^ 2 * G) := by
    ring
  have h_eq_hyp_9510 : h * η ≤ h * E := mul_le_mul_of_nonneg_left (le_trans h_le_hyp_514 (by rw [h_step_hyp_57566]; linarith)) infPlaceFinPlaceDiscrDef
  have witt_subspace_eq_lem_2272 : 16 * (2 * h * η * M) ≤ 2 * (k * t) * (E * M) := by
    have f1 := mul_le_mul_of_nonneg_right h_eq_hyp_9510 prop_fld_1538
    have f2 := mul_le_mul_of_nonneg_right hhk (mul_nonneg h_step_hyp_4904 prop_fld_1538)
    linarith
  have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_left hG h_le_hyp_11922
  have witt_subspace_le_lem_560 : 7 * Θ ^ (cN + 1) + 1 / 8 ≤ Θ ^ c / 2 := by
    have matrix_linear_eq_lem_9940 : (1 : ℝ) ≤ Θ ^ (cN + 1) := one_le_pow₀ h_le_hyp_10286
    linarith
  have core_arithmetic_eq_lem_5898 := mul_le_mul_of_nonneg_left witt_subspace_le_lem_560 (mul_nonneg h_le_hyp_11922 (mul_nonneg prop_fld_1538 h_step_hyp_4904))
  have val_mem_lem_44 := mul_le_mul_of_nonneg_left witt_subspace_eq_lem_2272 h_lt_hyp_976.le
  linarith

theorem sqrt_prop_lem_4 {k : ℕ} (hk : 1 ≤ k) {mvpoly_poly_coeff_le_lem_92 : ℕ} {t h M Θ w o h_step_hyp_30626 ε ϖ T V E : ℝ} (ht : 0 < t)
    (infPlaceFinPlaceDiscrDef : 0 ≤ h) (hM1 : 1 ≤ M) (h_le_hyp_10286 : 1 ≤ Θ) (core_arithmetic_eq_lem_17526 : (k : ℝ) ≤ t) (hw0 : 0 ≤ w) (hV0 : 0 ≤ V) (h_le_hyp_1724 : 0 ≤ o) (prop_fld_1244 : 0 ≤ h_step_hyp_30626)
    (h_mem_hyp_1504 : o + 3 * h_step_hyp_30626 ≤ 4 * V) (h_val_lt_hyp_40 : 20 / T ≤ 20 * V) (h_le_hyp_1948 : ε + 9 * ϖ ≤ 9 * E) (h_step_hyp_4904 : 0 ≤ E)
    (val_fld_2744 : k * Real.sqrt M * w ≤
      Real.sqrt (Θ ^ mvpoly_poly_coeff_le_lem_92) * M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V))) :
    k * Real.sqrt M * (t * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) ≤
      Θ ^ mvpoly_poly_coeff_le_lem_92 * (M * (9 * (k * t * E) + 5 * t + Real.sqrt (k * (k * t) * h * ϖ) + 26 * ((k * t + h) * V))) := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have prop_fld_1538 : (0 : ℝ) ≤ M := by linarith
  have h_sqrt_card_eq_hyp_2 := Real.sqrt_nonneg M
  have h_le_hyp_6800 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt prop_fld_1538
  have h_sqrt_hyp_6 : Real.sqrt M ≤ M := sqrt_le_lem_156 hM1
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ Θ ^ mvpoly_poly_coeff_le_lem_92 := one_le_pow₀ h_le_hyp_10286
  have h_lt_hyp_976 : (0 : ℝ) ≤ k * t := by positivity
  have h_le_hyp_6746 : (k : ℝ) * t * V ≤ (k * t + h) * V := by
    have := mul_nonneg infPlaceFinPlaceDiscrDef hV0
    have e : ((k : ℝ) * t + h) * V = k * t * V + h * V := by ring
    linarith
  have h_eq_hyp_1812 := mul_le_mul h_sqrt_hyp_6 h_mem_hyp_1504 (by linarith) prop_fld_1538
  have core_arithmetic_le_lem_4728 := mul_le_mul_of_nonneg_left h_eq_hyp_1812 h_lt_hyp_976
  have core_arithmetic_le_lem_2850 := mul_le_mul core_arithmetic_eq_lem_17526 h_sqrt_hyp_6 h_sqrt_card_eq_hyp_2 ht.le
  have core_arithmetic_le_lem_3670 : (k : ℝ) * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) =
      k * t * M * (ε + 9 * ϖ + 20 / T) := by
    calc _ = k * t * (Real.sqrt M * Real.sqrt M) * (ε + 9 * ϖ + 20 / T) := by ring
      _ = _ := by rw [h_le_hyp_6800]
  have core_arithmetic_le_lem_3792 : ε + 9 * ϖ + 20 / T ≤ 9 * E + 20 * V := by linarith
  have core_arithmetic_le_lem_5312 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3792 (mul_nonneg h_lt_hyp_976 prop_fld_1538)
  have core_arithmetic_le_lem_5848 := mul_le_mul_of_nonneg_left h_le_hyp_6746 prop_fld_1538
  have e : (k : ℝ) * Real.sqrt M * (t * (o + 3 * h_step_hyp_30626) + 4 + t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M + w + 1) =
      k * t * (Real.sqrt M * (o + 3 * h_step_hyp_30626)) + 4 * (k * Real.sqrt M) +
        k * Real.sqrt M * (t * (ε + 9 * ϖ + 20 / T) * Real.sqrt M) + k * Real.sqrt M * w + k * Real.sqrt M := by
    ring
  have hsq : Real.sqrt (Θ ^ mvpoly_poly_coeff_le_lem_92) ≤ Θ ^ mvpoly_poly_coeff_le_lem_92 := sqrt_le_lem_156 polynomial_rings_eq_lem_774
  have h_le_hyp_844 := Real.sqrt_nonneg ((k : ℝ) * (k * t) * h * ϖ)
  have h_le_hyp_9508 : 0 ≤ ((k : ℝ) * t + h) * V := mul_nonneg (by positivity) hV0
  have hnn : 0 ≤ M * (Real.sqrt (k * (k * t) * h * ϖ) + 2 * ((k * t + h) * V)) :=
    mul_nonneg prop_fld_1538 (by linarith)
  have mvpolyPolyDef_950 := mul_le_mul_of_nonneg_right hsq hnn
  have h_step_hyp_20744 : 0 ≤ M * (9 * (k * t * E) + 5 * t + 24 * ((k * t + h) * V)) :=
    mul_nonneg prop_fld_1538 (by have := mul_nonneg h_lt_hyp_976 h_step_hyp_4904; linarith)
  have core_arithmetic_eq_lem_9840 := mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_774 h_step_hyp_20744
  linarith

theorem core_arithmetic_prop_of_sqrt_lem {k : ℕ} (hk : 1 ≤ k) {c mvpoly_poly_coeff_le_lem_92 : ℕ} {t Θ M R₀ L Y err abs_ne_zero_lem_140 b w E PolynomialRingsNs1130 PolynomialRingsNs1896 : ℝ} (ht : 0 < t)
    (h_le_hyp_6660 : 0 < Θ) (prop_fld_1538 : 0 ≤ M) (hR₀ : 0 ≤ R₀) (h_le_hyp_4022 : 0 ≤ L) (h_mem_hyp_2608 : 0 ≤ Y) (hw0 : 0 ≤ w)
    (he₁ : Real.sqrt err / abs_ne_zero_lem_140 ≤ w) (he₂ : err / (abs_ne_zero_lem_140 * b) ≤ w) (h_step_hyp_29220 : b ≤ w + 1)
    (hτ : R₀ * k ^ 2 * L ≤ 414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t)
    (h_step_hyp_9322 : k * Real.sqrt M * (Y + w + 1) ≤ Θ ^ mvpoly_poly_coeff_le_lem_92 * (M * (9 * (k * t * E) + 5 * t + PolynomialRingsNs1130 + 26 * PolynomialRingsNs1896)))
    (h_step_hyp_4904 : 0 ≤ E) (h_le_hyp_844 : 0 ≤ PolynomialRingsNs1130) (h_le_hyp_9508 : 0 ≤ PolynomialRingsNs1896) (h_eq_hyp_6070 : 10 ^ 8 * Θ ^ (mvpoly_poly_coeff_le_lem_92 + 3) ≤ Θ ^ c) :
    12 * R₀ * k ^ 2 * L * (2 * (Y + Real.sqrt err / abs_ne_zero_lem_140) + b) + 4 * R₀ * k ^ 2 * L * err / (abs_ne_zero_lem_140 * b) ≤
      k * t * (Θ ^ c * (M * (k * t * E / 2 + t / 2 + PolynomialRingsNs1130 + PolynomialRingsNs1896))) := by
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_976 : (0 : ℝ) < k * t := mul_pos (by linarith) ht
  have val_fld_5648 := convex_measure_eq_lem_6668 hR₀ h_le_hyp_4022 h_mem_hyp_2608 hw0 he₁ he₂ h_step_hyp_29220 hτ
  have h_step_hyp_2606 : 4 * R₀ * k ^ 2 * L * err / (abs_ne_zero_lem_140 * b) = 4 * R₀ * k ^ 2 * L * (err / (abs_ne_zero_lem_140 * b)) := by ring
  have h_le_hyp_8488 : 0 ≤ (k : ℝ) * t * E := mul_nonneg h_lt_hyp_976.le h_step_hyp_4904
  have h_prod_ne_zero_hyp_6 : 0 ≤ M * (k * t * E / 2 + t / 2 + PolynomialRingsNs1130 + PolynomialRingsNs1896) := mul_nonneg prop_fld_1538 (by linarith)
  have val_fld_588 : 16560 * (M * (9 * (k * t * E) + 5 * t + PolynomialRingsNs1130 + 26 * PolynomialRingsNs1896)) ≤
      10 ^ 8 * (M * (k * t * E / 2 + t / 2 + PolynomialRingsNs1130 + PolynomialRingsNs1896)) := by
    have := mul_nonneg prop_fld_1538 h_le_hyp_8488
    have := mul_nonneg prop_fld_1538 ht.le
    have := mul_nonneg prop_fld_1538 h_le_hyp_844
    have := mul_nonneg prop_fld_1538 h_le_hyp_9508
    linarith
  have h_le_hyp_5894 := mul_le_mul_of_nonneg_left val_fld_588 (pow_nonneg h_le_hyp_6660.le (mvpoly_poly_coeff_le_lem_92 + 3))
  have h_le_hyp_13352 := mul_le_mul_of_nonneg_right h_eq_hyp_6070 h_prod_ne_zero_hyp_6
  have h_le_hyp_14684 := mul_le_mul_of_nonneg_left h_step_hyp_9322
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16560) h_lt_hyp_976.le) (pow_nonneg h_le_hyp_6660.le 3))
  have eA : 40 * (414 * Θ ^ 3 * Real.sqrt M * k ^ 2 * t) * (Y + w + 1) =
      16560 * (k * t) * Θ ^ 3 * (k * Real.sqrt M * (Y + w + 1)) := by ring
  have eB : 16560 * ((k : ℝ) * t) * Θ ^ 3 * (Θ ^ mvpoly_poly_coeff_le_lem_92 * (M * (9 * (k * t * E) + 5 * t + PolynomialRingsNs1130 + 26 * PolynomialRingsNs1896))) =
      k * t * (Θ ^ (mvpoly_poly_coeff_le_lem_92 + 3) * (16560 * (M * (9 * (k * t * E) + 5 * t + PolynomialRingsNs1130 + 26 * PolynomialRingsNs1896)))) := by ring
  have h_le_hyp_15182 := mul_le_mul_of_nonneg_left h_le_hyp_5894 h_lt_hyp_976.le
  have h_eq_hyp_364 := mul_le_mul_of_nonneg_left h_le_hyp_13352 h_lt_hyp_976.le
  have polynomialRingsDef_244 : (k : ℝ) * t * (Θ ^ (mvpoly_poly_coeff_le_lem_92 + 3) * (10 ^ 8 * (M * (k * t * E / 2 + t / 2 + PolynomialRingsNs1130 + PolynomialRingsNs1896)))) =
      k * t * (10 ^ 8 * Θ ^ (mvpoly_poly_coeff_le_lem_92 + 3) * (M * (k * t * E / 2 + t / 2 + PolynomialRingsNs1130 + PolynomialRingsNs1896))) := by ring
  rw [h_step_hyp_2606]
  linarith only [val_fld_5648, eA, h_le_hyp_14684, eB, h_le_hyp_15182, polynomialRingsDef_244, h_eq_hyp_364]

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734.CoreArithmeticNs470
