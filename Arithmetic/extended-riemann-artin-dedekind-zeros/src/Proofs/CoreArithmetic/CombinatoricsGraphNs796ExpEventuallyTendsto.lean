module

public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796

open AnalyticZeroFree

theorem exp_eventually_of_tendsto_lem {T c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hc : 0 < c) : Real.exp (5000 * c) ≤ T ^ c := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [Real.rpow_def_of_pos val_fld_2864]
  apply Real.exp_le_exp.mpr
  have h_step_hyp_48100 : 1 ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hl : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log T := Real.log_le_log (by positivity) hT
  rw [Real.log_pow] at hl
  push_cast at hl
  nlinarith

theorem core_arithmetic_le_lem_2074 {T e τ : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ 20)⁻¹) (h_le_hyp_8702 : 0 ≤ τ)
    (hτ : τ ≤ (e / T) ^ 4) : coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 2 * (T ^ 2)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have he1 : e ≤ 1 := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822))
  have h_ideal_eq_hyp_18 : e / T ≤ 1 := by rw [div_le_one val_fld_2864]; linarith
  have h_step_hyp_1286 : τ ≤ (T ^ 20)⁻¹ := by
    have h1 : (e / T) ^ 4 ≤ e / T := pow_le_of_le_one (by positivity) h_ideal_eq_hyp_18 (by norm_num)
    have h2 : e / T ≤ e := div_le_self he0 val_fld_5822
    linarith
  have h_le_hyp_11598 : (T ^ 20)⁻¹ ≤ (T ^ 10)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  set π := 2 * (T ^ 10)⁻¹ + 2 * τ with hπ
  have nat_deg_lt_fld_2 : 0 ≤ π := by positivity
  have h_le_hyp_1878 : π ≤ 4 * (T ^ 10)⁻¹ := by linarith
  have hx : (0 : ℝ) < (T ^ 2)⁻¹ := by positivity
  have hx1 : (T ^ 2)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by nlinarith)
  have hA : π ≤ ((T ^ 2)⁻¹) ^ 4 := by
    have : 4 * (T ^ 10)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 10)⁻¹ = (T ^ 10 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
      rw [this, show 2 * 4 = 8 by norm_num]
      have h_dvd_hyp_98 : 0 < T ^ 8 := by positivity
      have h2 : 4 ≤ T ^ 2 := by nlinarith
      nlinarith
    linarith
  have hB : π * T ≤ ((T ^ 2)⁻¹) ^ 2 := by
    have h1 : π * T ≤ 4 * (T ^ 10)⁻¹ * T := mul_le_mul_of_nonneg_right h_le_hyp_1878 val_fld_2864.le
    have h2 : 4 * (T ^ 10)⁻¹ * T = 4 * (T ^ 9)⁻¹ := by field_simp
    have h3 : 4 * (T ^ 9)⁻¹ ≤ ((T ^ 2)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      rw [show 4 * (T ^ 9)⁻¹ = (T ^ 9 / 4)⁻¹ by field_simp]
      apply inv_anti₀ (by positivity)
      have : T ^ 9 = T ^ 5 * T ^ 4 := by ring
      rw [this]
      have h5 : 4 ≤ T ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 5)
      have h4 : 0 < T ^ 4 := by positivity
      nlinarith
    linarith
  have h := ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1002.convex_measure_le_lem_2816 nat_deg_lt_fld_2 hx hx1 hA hB
  unfold coreArithmeticDef_620
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  exact Real.sqrt_le_sqrt h

theorem core_arithmetic_le_lem_2392 {T τ' S : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ') (hτ' : τ' ≤ (T ^ 9)⁻¹) (hS0 : 0 ≤ S)
    (hS : S ≤ T ^ 2) : artinGaloisDef_72 τ' S ≤ 2 * (T ^ 2)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have matrix_linear_eq_zero_lem_1390 : 0 < (T ^ 9)⁻¹ := by positivity
  have hi1 : (T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ val_fld_5822)
  have h1 : τ' ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hτ' (by norm_num)
  have h2 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_ge matrix_linear_eq_zero_lem_1390 hi1 (by norm_num)
  have h3 : ((T ^ 9)⁻¹) ^ ((1 : ℝ) / 2) ≤ (T ^ 4)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (T ^ 4)⁻¹)]
    apply Real.sqrt_le_sqrt
    rw [inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have h4 : τ' * S ≤ (T ^ 4)⁻¹ := by
    have h5 : τ' * S ≤ (T ^ 9)⁻¹ * T ^ 2 := mul_le_mul hτ' hS hS0 matrix_linear_eq_zero_lem_1390.le
    have core_arithmetic_eq_lem_23628 : (T ^ 9)⁻¹ * T ^ 2 = (T ^ 7)⁻¹ := by field_simp
    have h7 : (T ^ 7)⁻¹ ≤ (T ^ 4)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
    linarith
  unfold artinGaloisDef_72
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (T ^ 2)⁻¹)]
  apply Real.sqrt_le_sqrt
  have h_dvd_hyp_98 : (2 * (T ^ 2)⁻¹) ^ 2 = 4 * (T ^ 4)⁻¹ := by field_simp; ring
  rw [h_dvd_hyp_98]
  linarith

theorem artin_galois_le_lem_2828 {T e τ τ' S d : ℝ} {M : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ T ^ (-20 : ℝ)) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (e / T) ^ 4) (hM : (M : ℝ) ≤ T ^ (1 / 1000 : ℝ))
    (h0 : 0 ≤ τ') (hτ' : τ' ≤ M * (T ^ 10)⁻¹) (hS0 : 0 ≤ S) (hS : S ≤ M * T ^ (1 / 1000 : ℝ)) :
    d + M * (50 * e + 20 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * τ) T) + T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M +
        8 * artinGaloisDef_72 τ' S ≤ d + T ^ (-((1 / 3 : ℝ) ^ 2)) * Real.sqrt M := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (100 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have h_step_hyp_35622 : (2 : ℝ) ≤ T ^ (2 / 9 : ℝ) := by
    refine le_trans ?_ (exp_eventually_of_tendsto_lem hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (2 / 9 : ℝ))]
  have h_le_hyp_7580 : (212 : ℝ) ≤ T ^ (8 / 9 : ℝ) := by
    refine le_trans ?_ (exp_eventually_of_tendsto_lem hT (by norm_num))
    linarith [Real.add_one_le_exp (5000 * (8 / 9 : ℝ))]
  clear hT
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  rcases Nat.eq_zero_or_pos M with prop_fld_1538 | prop_fld_1538
  · subst prop_fld_1538
    have h_le_hyp_11832 : τ' = 0 := by simp at hτ'; linarith
    have h_le_hyp_15096 : S = 0 := by simp at hS; linarith
    subst h_le_hyp_11832 h_le_hyp_15096
    simp [artinGaloisDef_72]
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast prop_fld_1538
  have h_step_hyp_29554 : (M : ℝ) ≤ T := by
    refine hM.trans ?_
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = T := Real.rpow_one T
  have matrix_linear_eq_zero_lem_1192 : e ≤ (T ^ 20)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le] at he
    exact_mod_cast he
  have hf := core_arithmetic_le_lem_2074 h_le_hyp_13692 he0 matrix_linear_eq_zero_lem_1192 h_le_hyp_8702 hτ
  have h_le_hyp_11598 : (T ^ 20)⁻¹ ≤ (T ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 (by norm_num))
  have hδ : (M : ℝ) * (50 * e + 20 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ 90 * T⁻¹ := by
    have h1 : 50 * e + 20 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * τ) T ≤ 90 * (T ^ 2)⁻¹ := by linarith
    have h2 : (M : ℝ) * (50 * e + 20 * coreArithmeticDef_620 (2 * (T ^ 10)⁻¹ + 2 * τ) T) ≤ T * (90 * (T ^ 2)⁻¹) :=
      mul_le_mul h_step_hyp_29554 h1 (by unfold coreArithmeticDef_620; positivity) val_fld_2864.le
    have h3 : T * (90 * (T ^ 2)⁻¹) = 90 * T⁻¹ := by field_simp
    linarith
  have h_le_hyp_6486 : τ' ≤ (T ^ 9)⁻¹ := by
    have h1 : (M : ℝ) * (T ^ 10)⁻¹ ≤ T * (T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right h_step_hyp_29554 (by positivity)
    have h2 : T * (T ^ 10)⁻¹ = (T ^ 9)⁻¹ := by field_simp
    linarith
  have hS2 : S ≤ T ^ 2 := by
    have h1 : T ^ (1 / 1000 : ℝ) ≤ T := by
      calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = T := Real.rpow_one T
    have h2 : (M : ℝ) * T ^ (1 / 1000 : ℝ) ≤ T * T := mul_le_mul h_step_hyp_29554 h1 (by positivity) val_fld_2864.le
    nlinarith
  have hκ := core_arithmetic_le_lem_2392 h_le_hyp_13692 h0 h_le_hyp_6486 hS0 hS2
  have hκ' : 8 * artinGaloisDef_72 τ' S ≤ 16 * T⁻¹ := by
    have h1 : (T ^ 2)⁻¹ ≤ T⁻¹ := inv_anti₀ val_fld_2864 (by nlinarith)
    linarith
  have hsq : (1 : ℝ) ≤ Real.sqrt M := by rw [Real.one_le_sqrt]; exact hM1
  set a := T ^ (-((1 / 3 : ℝ) ^ 2)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos val_fld_2864 _
  have h13 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a * (T ^ (2 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]
    norm_num
  have h_ideal_le_hyp_20 : T⁻¹ = a * (T ^ (8 / 9 : ℝ))⁻¹ := by
    rw [ha, ← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864, ← Real.rpow_neg_one]
    norm_num
  have h_le_hyp_1104 : (T ^ (2 / 9 : ℝ))⁻¹ ≤ 1 / 2 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h_step_hyp_35622
  have h_le_hyp_2774 : (T ^ (8 / 9 : ℝ))⁻¹ ≤ 1 / 212 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_7580
  have hA : T ^ (-((1 / 3 : ℝ) ^ 1)) * Real.sqrt M ≤ a / 2 * Real.sqrt M := by
    rw [h13]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have := mul_le_mul_of_nonneg_left h_le_hyp_1104 ha0.le
    linarith
  have hB : 106 * T⁻¹ ≤ a / 2 * Real.sqrt M := by
    rw [h_ideal_le_hyp_20]
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_2774 ha0.le
    have h2 : a / 2 ≤ a / 2 * Real.sqrt M := le_mul_of_one_le_right (by positivity) hsq
    nlinarith
  have hsum : a / 2 * Real.sqrt M + a / 2 * Real.sqrt M = a * Real.sqrt M := by ring
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.CombinatoricsGraphNs796
