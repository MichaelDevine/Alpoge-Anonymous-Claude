module
public import Mathlib

@[expose] public section

namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206

theorem log_le_lem_1496 {T β CoreArithmeticNs3504 artinGaloisDef_1328 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T)
    (hc0 : 0 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (hR : 1 ≤ R) :
    0 ≤ CoreArithmeticNs3504 * (β * R) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) ∧
    CoreArithmeticNs3504 * (β * R) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) ≤
      β * (19 * T ^ 204 * R ^ 2) := by
  have val_fld_2864 : 0 < T := by linarith
  have hS : 0 < T ^ 200 := pow_pos val_fld_2864 200
  have hA : CoreArithmeticNs3504 * (R + 2) ≤ 3 * T * R := by nlinarith
  have hA1 : 1 ≤ CoreArithmeticNs3504 * (R + 2) := by nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) := by
    rw [div_inv_eq_mul]
    apply Real.log_nonneg
    have : 1 ≤ T ^ 200 := one_le_pow₀ (by linarith)
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) ≤ 6 * T ^ 201 * R := by
    rw [div_inv_eq_mul]
    refine (Real.log_le_self (by positivity)).trans ?_
    have h1 : T ^ 201 = T * T ^ 200 := by ring
    rw [h1]
    have := mul_le_mul_of_nonneg_right hA hS.le
    nlinarith
  set MatrixLinearNs1324 := Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) with h_step_hyp_54720
  have h_le_hyp_2026 : artinGaloisDef_1328 * CoreArithmeticNs3504 ≤ T * T := mul_le_mul h_card_hyp_30 h_step_hyp_44056 (by linarith) val_fld_2864.le
  have h_step_hyp_12686 : 0 ≤ artinGaloisDef_1328 * CoreArithmeticNs3504 := mul_nonneg hc0 (by linarith)
  have h_step_hyp_9380 : artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) ≤ T * T * (3 * T * R) :=
    mul_le_mul h_le_hyp_2026 hA (by linarith) (by positivity)
  have h_le_hyp_2082 : 0 ≤ artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) := mul_nonneg h_step_hyp_12686 (by linarith)
  have h2 : artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * MatrixLinearNs1324 ≤ T * T * (3 * T * R) * (6 * T ^ 201 * R) :=
    mul_le_mul h_step_hyp_9380 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
  have h_le_hyp_11598 : 0 ≤ artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * MatrixLinearNs1324 := mul_nonneg h_le_hyp_2082 h_log_le_hyp_998
  have h3 : CoreArithmeticNs3504 * (β * R) ≤ T * (β * R) := mul_le_mul_of_nonneg_right h_step_hyp_44056 (by positivity)
  have h_le_hyp_10858 : 0 ≤ CoreArithmeticNs3504 * (β * R) := by positivity
  have e : T * T * (3 * T * R) * (6 * T ^ 201 * R) = 18 * (T ^ 204 * R ^ 2) := by ring
  have h_step_hyp_26376 : T ≤ T ^ 204 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 204 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_eq_hyp_1778 : R ≤ R ^ 2 := by nlinarith
  have h4 : T * R ≤ T ^ 204 * R ^ 2 := mul_le_mul h_step_hyp_26376 h_eq_hyp_1778 (by linarith) (by positivity)
  have h_step_hyp_61424 : 0 ≤ T ^ 204 * R ^ 2 := by positivity
  have h5 : 18 * (T ^ 204 * R ^ 2) ≤ 18 * (β * (T ^ 204 * R ^ 2)) := by
    have := mul_le_mul_of_nonneg_right hβ h_step_hyp_61424
    linarith
  have core_arithmetic_eq_lem_23628 : T * (β * R) = β * (T * R) := by ring
  have h7 : β * (T * R) ≤ β * (T ^ 204 * R ^ 2) := mul_le_mul_of_nonneg_left h4 (by linarith)
  refine ⟨by linarith, ?_⟩
  have e2 : β * (19 * T ^ 204 * R ^ 2) = β * (T ^ 204 * R ^ 2) + 18 * (β * (T ^ 204 * R ^ 2)) := by ring
  rw [e2]
  linarith

theorem log_le_lem_842 {T β CoreArithmeticNs3504 core_arithmetic_lt_lem_528 artinGaloisDef_1328 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T)
    (core_arithmetic_exists_lem_828 : 0 ≤ core_arithmetic_lt_lem_528) (h_step_hyp_60940 : core_arithmetic_lt_lem_528 ≤ T) (hc0 : 0 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (hR : 1 ≤ R) :
    core_arithmetic_lt_lem_528 * (8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 * (CoreArithmeticNs3504 * (β * R) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ β * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_le_lem_1496 hT hβ hN1 h_step_hyp_44056 hc0 h_card_hyp_30 hR
  have val_fld_2864 : 0 < T := by linarith
  have hA : CoreArithmeticNs3504 * (R + 2) ≤ 3 * T * R := by nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ CoreArithmeticNs3504 * (R + 2) := by nlinarith
  have prop_fld_854 : CoreArithmeticNs3504 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by linarith) h_step_hyp_44056 3
  rw [div_eq_mul_inv, inv_pow, inv_inv]
  set I := CoreArithmeticNs3504 * (β * R) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) * Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹) with h_step_hyp_26416
  have h1 : 8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 ≤ 8 * (3 * T * R) * T ^ 3 :=
    mul_le_mul (by linarith) prop_fld_854 (by positivity) (by positivity)
  have h_step_hyp_48100 : 0 ≤ 8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h2 : 8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 * I ≤ 8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2)) :=
    mul_le_mul h1 hI hI0 (by positivity)
  have h3 : core_arithmetic_lt_lem_528 * (8 * (CoreArithmeticNs3504 * (R + 2)) * CoreArithmeticNs3504 ^ 3 * I) ≤
      T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) :=
    mul_le_mul h_step_hyp_60940 h2 (mul_nonneg h_step_hyp_48100 hI0) val_fld_2864.le
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (T ^ 200) ^ 3)
  refine h4.trans ?_
  have e : T * (8 * (3 * T * R) * T ^ 3 * (β * (19 * T ^ 204 * R ^ 2))) * (T ^ 200) ^ 3 =
      456 * T ^ 809 * (β * R ^ 3) := by ring
  rw [e]
  have h_le_hyp_14832 : (456 : ℝ) ≤ T ^ 191 := by
    have : T ^ 2 ≤ T ^ 191 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have h5 : 456 * T ^ 809 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 809 * T ^ 191 := by ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left h_le_hyp_14832 (pow_pos val_fld_2864 809).le
    linarith
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ β * R ^ 3)
  have matrix_linear_eq_lem_9940 : β * (T ^ 1000 * R ^ 3) = T ^ 1000 * (β * R ^ 3) := by ring
  rw [matrix_linear_eq_lem_9940]
  exact this

theorem log_le_lem_712 {T β CoreArithmeticNs3504 artinGaloisDef_1328 MatrixLinearNs298 R : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T)
    (hc0 : 0 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298) (h_measurable_hyp_14 : MatrixLinearNs298 ≤ β * T ^ 2) (hR : 1 ≤ R) :
    MatrixLinearNs298 * (CoreArithmeticNs3504 * (β * R) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (R + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (R + 2)) / (T ^ 200)⁻¹)) ≤ β ^ 2 * (T ^ 1000 * R ^ 3) := by
  obtain ⟨hI0, hI⟩ := log_le_lem_1496 hT hβ hN1 h_step_hyp_44056 hc0 h_card_hyp_30 hR
  have val_fld_2864 : 0 < T := by linarith
  have h1 := mul_le_mul h_measurable_hyp_14 hI hI0 (by positivity)
  refine h1.trans ?_
  have e : β * T ^ 2 * (β * (19 * T ^ 204 * R ^ 2)) = β ^ 2 * (19 * T ^ 206 * R ^ 2) := by ring
  rw [e]
  have h_eq_hyp_1574 : 19 * T ^ 206 ≤ T ^ 1000 := by
    have e2 : T ^ 1000 = T ^ 206 * T ^ 794 := by ring
    have : T ^ 2 ≤ T ^ 794 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h' : (19 : ℝ) ≤ T ^ 794 := by nlinarith
    rw [e2]
    have := mul_le_mul_of_nonneg_left h' (pow_pos val_fld_2864 206).le
    linarith
  have h_le_hyp_574 : R ^ 2 ≤ R ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have h2 : 19 * T ^ 206 * R ^ 2 ≤ T ^ 1000 * R ^ 3 :=
    mul_le_mul h_eq_hyp_1574 h_le_hyp_574 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem log_le_lem_1126 {T β CoreArithmeticNs3504 core_arithmetic_lt_lem_528 artinGaloisDef_1328 Λ : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T)
    (core_arithmetic_exists_lem_828 : 0 ≤ core_arithmetic_lt_lem_528) (h_step_hyp_60940 : core_arithmetic_lt_lem_528 ≤ T) (hc0 : 0 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (hΛ : (β * T) ^ (3 * cH + 1000) ≤ Λ) :
    core_arithmetic_lt_lem_528 * (8 * (CoreArithmeticNs3504 * (T ^ cH + 2)) * CoreArithmeticNs3504 ^ 3 * (CoreArithmeticNs3504 * (β * T ^ cH) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (T ^ cH + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (T ^ cH + 2)) / (T ^ 200)⁻¹))) / ((T ^ 200)⁻¹) ^ 3 ≤ Λ := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (log_le_lem_842 hT hβ hN1 h_step_hyp_44056 core_arithmetic_exists_lem_828 h_step_hyp_60940 hc0 h_card_hyp_30 hR).trans (le_trans ?_ hΛ)
  have val_fld_2864 : 0 < T := by linarith
  have hb : β ≤ β ^ (3 * cH + 1000) := by
    have := pow_le_pow_right₀ hβ (show 1 ≤ 3 * cH + 1000 by omega)
    simpa using this
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem log_le_lem_996 {T β CoreArithmeticNs3504 artinGaloisDef_1328 MatrixLinearNs298 : ℝ} {cH : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hN1 : 1 ≤ CoreArithmeticNs3504) (h_step_hyp_44056 : CoreArithmeticNs3504 ≤ T)
    (hc0 : 0 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ≤ T) (h_le_hyp_13260 : 0 ≤ MatrixLinearNs298) (h_measurable_hyp_14 : MatrixLinearNs298 ≤ β * T ^ 2) :
    MatrixLinearNs298 * (CoreArithmeticNs3504 * (β * T ^ cH) + artinGaloisDef_1328 * CoreArithmeticNs3504 * (CoreArithmeticNs3504 * (T ^ cH + 2)) *
      Real.log (2 * (CoreArithmeticNs3504 * (T ^ cH + 2)) / (T ^ 200)⁻¹)) ≤ (β * T) ^ (3 * cH + 1000) := by
  have hR : 1 ≤ T ^ cH := one_le_pow₀ (by linarith)
  refine (log_le_lem_712 hT hβ hN1 h_step_hyp_44056 hc0 h_card_hyp_30 h_le_hyp_13260 h_measurable_hyp_14 hR).trans ?_
  have val_fld_2864 : 0 < T := by linarith
  have hb : β ^ 2 ≤ β ^ (3 * cH + 1000) := pow_le_pow_right₀ hβ (by omega)
  have e : (β * T) ^ (3 * cH + 1000) = β ^ (3 * cH + 1000) * (T ^ 1000 * (T ^ cH) ^ 3) := by
    rw [mul_pow, ← pow_mul, pow_add T]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
