module

public import Mathlib

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1888

theorem core_arithmetic_le_lem_1114 {T e CoreArithmeticNs1650 Hc IsMvpolyPolyExistsPred160 : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e * T ^ 20 ≤ 1)
    (hs : CoreArithmeticNs1650 ≤ 2 * T) (hc : Hc ≤ 2 * T) (hg : IsMvpolyPolyExistsPred160 ≤ 2 * T) :
    1 / T + 2 * (50 * e) +
        √(2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √CoreArithmeticNs1650) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
          50 * e * √Hc)) +
        √(2 * ((T ^ 10)⁻¹ + 50 * e * √IsMvpolyPolyExistsPred160) + 2 * (100 * e * T)) ≤ 10 / T := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have hsq : ∀ {h : ℝ}, h ≤ 2 * T → √h ≤ T := by
    intro h hh
    calc √h ≤ √(T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq val_fld_2864.le
  have s1 := hsq hs
  have s2 := hsq hc
  have witt_subspace_eq_lem_2272 := hsq hg
  have h_step_hyp_38604 : √T ≤ T := hsq (by linarith)
  have s1' := Real.sqrt_nonneg CoreArithmeticNs1650
  have s2' := Real.sqrt_nonneg Hc
  have h_le_hyp_6438 := Real.sqrt_nonneg IsMvpolyPolyExistsPred160
  have h_sqrt_eq_hyp := Real.sqrt_nonneg T
  have h_le_hyp_11770 : (1000 : ℝ) ≤ T ^ 14 := by
    calc (1000 : ℝ) ≤ 100 ^ 14 := by norm_num
      _ ≤ T ^ 14 := pow_le_pow_left₀ (by norm_num) hT 14
  have core_arithmetic_eq_lem_23628 : e * T ^ 6 ≤ 1 / 1000 := by
    have val_fld_1694 : 0 ≤ e * T ^ 6 := by positivity
    have : e * T ^ 6 * T ^ 14 ≤ 1 := by rw [mul_assoc, ← pow_add]; exact he
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  have val_fld_5458 : (1000 : ℝ) ≤ T ^ 5 := by
    calc (1000 : ℝ) ≤ 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have ho : (T ^ 10)⁻¹ * T ^ 5 ≤ 1 / 1000 := by
    rw [show (T ^ 10)⁻¹ * T ^ 5 = (T ^ 5)⁻¹ by field_simp]
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) val_fld_5458
  have h_step_hyp_43854 : (T ^ 10)⁻¹ * T ^ 2 ≤ (T ^ 10)⁻¹ * T ^ 5 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)
  have val_fld_5644 : T ^ 3 ≤ T ^ 6 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_le_hyp_14072 : T ≤ T ^ 6 := by simpa using pow_le_pow_right₀ val_fld_5822 (show 1 ≤ 6 by norm_num)
  have h_step_hyp_56254 : e * T ^ 3 ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left val_fld_5644 he0
  have h_step_hyp_63284 : e * T ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h_le_hyp_14072 he0
  have t2 : T ^ 3 * (e * √CoreArithmeticNs1650) * T ^ 2 ≤ e * T ^ 6 := by
    have : T ^ 3 * (e * √CoreArithmeticNs1650) * T ^ 2 = (e * T ^ 5) * √CoreArithmeticNs1650 := by ring
    rw [this]
    calc (e * T ^ 5) * √CoreArithmeticNs1650 ≤ (e * T ^ 5) * T := mul_le_mul_of_nonneg_left s1 (by positivity)
      _ = e * T ^ 6 := by ring
  have matrix_linear_le_lem_2088 : e * (1 + T ^ 3) * √T * T ^ 2 ≤ 2 * (e * T ^ 6) := by
    have a1 : 1 + T ^ 3 ≤ 2 * T ^ 3 := by nlinarith [pow_le_pow_right₀ val_fld_5822 (show 0 ≤ 3 by norm_num)]
    calc e * (1 + T ^ 3) * √T * T ^ 2 ≤ e * (2 * T ^ 3) * T * T ^ 2 := by gcongr
      _ = 2 * (e * T ^ 6) := by ring
  have matrix_linear_lt_lem_352 : e * √Hc * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √Hc * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have matrix_linear_eq_lem_12402 : e * √IsMvpolyPolyExistsPred160 * T ^ 2 ≤ e * T ^ 3 := by
    calc e * √IsMvpolyPolyExistsPred160 * T ^ 2 ≤ e * T * T ^ 2 := by gcongr
      _ = e * T ^ 3 := by ring
  have h_eq_hyp_7502 : T / (2 * T ^ 3) * T ^ 2 = 1 / 2 := by field_simp
  have hA : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √CoreArithmeticNs1650) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
      50 * e * √Hc) ≤ (2 / T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have ex : 2 * (2 * T ^ 3 * ((T ^ 10)⁻¹ + 50 * e * √CoreArithmeticNs1650) + T / (2 * T ^ 3) + 50 * e * (1 + T ^ 3) * √T +
        50 * e * √Hc) * T ^ 2 = 4 * ((T ^ 10)⁻¹ * T ^ 5) + 200 * (T ^ 3 * (e * √CoreArithmeticNs1650) * T ^ 2) +
        2 * (T / (2 * T ^ 3) * T ^ 2) + 100 * (e * (1 + T ^ 3) * √T * T ^ 2) + 100 * (e * √Hc * T ^ 2) := by ring
    rw [ex]
    linarith
  have hB : 2 * ((T ^ 10)⁻¹ + 50 * e * √IsMvpolyPolyExistsPred160) + 2 * (100 * e * T) ≤ (1 / T) ^ 2 := by
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    have ex : (2 * ((T ^ 10)⁻¹ + 50 * e * √IsMvpolyPolyExistsPred160) + 2 * (100 * e * T)) * T ^ 2 =
        2 * ((T ^ 10)⁻¹ * T ^ 2) + 100 * (e * √IsMvpolyPolyExistsPred160 * T ^ 2) + 200 * (e * T ^ 3) := by ring
    rw [ex]
    linarith
  have submoduleDef_132 := (Real.sqrt_le_sqrt hA).trans_eq (Real.sqrt_sq (by positivity))
  have polynomialRingsDef_984 := (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_sq (by positivity))
  have h_le_hyp_7704 : 2 * (50 * e) ≤ 1 / T := by
    rw [le_div_iff₀ val_fld_2864]; linarith
  have : 1 / T + 1 / T + 2 / T + 1 / T ≤ 10 / T := by
    have e1 : 1 / T + 1 / T + 2 / T + 1 / T = 5 / T := by ring
    rw [e1]
    exact div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs50.ConvexMeasureNs1888
