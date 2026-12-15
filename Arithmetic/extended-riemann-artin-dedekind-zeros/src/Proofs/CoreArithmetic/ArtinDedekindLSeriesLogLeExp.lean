module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogPrimeSumPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries

theorem log_le_of_exp_lem_54 {θ Z : ℝ} {m : ℕ} (IsConvexMeasureExistsPred82 : 0 ≤ Z) (h_ne_zero_hyp_2022 : 0 ≤ θ)
    (hθ : θ ≤ Real.exp (Z ^ m)) : Real.log (1 + θ) ≤ 1 + Z ^ m := by
  have he : 1 ≤ Real.exp (Z ^ m) := Real.one_le_exp (pow_nonneg IsConvexMeasureExistsPred82 m)
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  calc Real.log (1 + θ) ≤ Real.log (2 * Real.exp (Z ^ m)) :=
        Real.log_le_log (by linarith) (by linarith)
    _ = Real.log 2 + Z ^ m := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ 1 + Z ^ m := by linarith

theorem log_sqrt_le_lem_10 {h : ℝ} (hh : 1 ≤ h) : Real.log h ^ 2 ≤ 16 * Real.sqrt h := by
  have h0 : 0 ≤ h := by linarith
  set r := Real.sqrt (Real.sqrt h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by linarith))
  have norm_le_lem_480 : r ^ 2 = Real.sqrt h := Real.sq_sqrt (Real.sqrt_nonneg h)
  have h_step_hyp_51420 : r ^ 4 = h := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, norm_le_lem_480, Real.sq_sqrt h0]
  have diff_on_diff_exists_lem_8 : Real.log h = 4 * Real.log r := by
    rw [← h_step_hyp_51420, Real.log_pow]; norm_num
  have hlr : Real.log r ≤ r := by
    have := Real.log_le_sub_one_of_pos hr0; linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log h := Real.log_nonneg hh
  have h_log_le_hyp_772 : 0 ≤ Real.log r := by linarith
  calc Real.log h ^ 2 = 16 * Real.log r ^ 2 := by rw [diff_on_diff_exists_lem_8]; ring
    _ ≤ 16 * r ^ 2 := by gcongr
    _ = 16 * Real.sqrt h := by rw [norm_le_lem_480]

theorem log_le_of_exp_abs_lem (C Z h θ x s artinGaloisDef_1328 : ℝ) (m : ℕ) (IsConvexMeasureExistsPred82 : 100 ≤ Z) (h_eq_hyp_8466 : 6000 * |C| + 2 ≤ Z) (hx : 1 ≤ x)
    (h_step_hyp_54742 : x ≤ Z) (h_ne_zero_hyp_2022 : 0 ≤ θ) (hθ : θ ≤ Real.exp (Z ^ m)) (prop_fld_2202 : |artinGaloisDef_1328| ≤ Z)
    (hh : Z ^ (10 * m + 100) ≤ h) (hs0 : 0 ≤ s) (core_arithmetic_eq_lem_15176 : x ^ 6 * s ≤ Z) :
    C * artinGaloisDef_1328 * Z ^ 20 * Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) ^ 2 + 10 ≤ h := by
  have val_fld_588 : 1 ≤ Z := by linarith
  have h_diff_hyp : 0 < Z := by linarith
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_588) hh
  have infPlaceFinPlaceDiscrDef : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hw0 : 0 ≤ h * x * x ^ 5 * s := by positivity
  have hy : Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹ =
      Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) * (x * (1 + θ)) := by rw [div_inv_eq_mul]
  have diff_on_diff_exists_lem_8 : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) =
      20 * Real.log Z + Real.log (1 + θ + h * x * x ^ 5 * s) + (Real.log x + Real.log (1 + θ)) := by
    rw [hy, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  have h_zmod_ne_zero_hyp_6 : Real.log Z ≤ Z := by have := Real.log_le_sub_one_of_pos h_diff_hyp; linarith
  have h_step_hyp_15620 : Real.log x ≤ Z := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have h_le_hyp_7220 := log_le_of_exp_lem_54 h_diff_hyp.le h_ne_zero_hyp_2022 hθ
  have abs_sum_le_lem_246 : 0 ≤ x ^ 6 * s := by positivity
  have h_log_height_eq_hyp_10 : Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log (1 + θ) + Real.log h + Z := by
    have hle : 1 + θ + h * x * x ^ 5 * s ≤ (1 + θ) * (h * (1 + x ^ 6 * s)) := by
      have e : h * x * x ^ 5 * s = h * (x ^ 6 * s) := by ring
      have e2 : (1 + θ) * (h * (1 + x ^ 6 * s)) = h + h * (x ^ 6 * s) + θ * h + θ * (h * (x ^ 6 * s)) := by ring
      rw [e, e2]
      have t1 := mul_nonneg h_ne_zero_hyp_2022 (mul_nonneg infPlaceFinPlaceDiscrDef.le abs_sum_le_lem_246)
      have t2 := mul_le_mul_of_nonneg_left h_step_hyp_26740 h_ne_zero_hyp_2022
      rw [mul_one] at t2
      linarith
    have val_fld_1682 : Real.log (1 + x ^ 6 * s) ≤ x ^ 6 * s := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + x ^ 6 * s by linarith); linarith
    calc Real.log (1 + θ + h * x * x ^ 5 * s) ≤ Real.log ((1 + θ) * (h * (1 + x ^ 6 * s))) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log (1 + θ) + (Real.log h + Real.log (1 + x ^ 6 * s)) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      _ ≤ Real.log (1 + θ) + Real.log h + Z := by linarith
  have h_log_le_hyp_972 : 0 ≤ Real.log Z := Real.log_nonneg val_fld_588
  have h_log_le_hyp_1048 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_log_le_hyp_572 : 0 ≤ Real.log (1 + θ) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_1132 : 0 ≤ Real.log (1 + θ + h * x * x ^ 5 * s) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_384 : 0 ≤ Real.log h := Real.log_nonneg h_step_hyp_26740
  set M : ℝ := Z ^ (m + 1) with hM
  have h_mem_hyp_158 : Z ≤ M := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (m + 1) := pow_le_pow_right₀ val_fld_588 (by omega)
  have h_le_hyp_14412 : Z ^ m ≤ M := pow_le_pow_right₀ val_fld_588 (by omega)
  have hM1 : 1 ≤ M := le_trans val_fld_588 h_mem_hyp_158
  generalize hΛ : Real.log (Z ^ 20 * (1 + θ + h * x * x ^ 5 * s) / (x * (1 + θ))⁻¹) = Λ at diff_on_diff_exists_lem_8 ⊢
  have h_le_hyp_6862 : 0 ≤ Λ := by rw [diff_on_diff_exists_lem_8]; positivity
  have h_le_hyp_6234 : Λ ≤ Real.log h + 26 * M := by rw [diff_on_diff_exists_lem_8]; linarith
  have h_sqrt_le_hyp_32 : Λ ^ 2 ≤ 32 * Real.sqrt h + 1352 * M ^ 2 := by
    have h1 : Λ ^ 2 ≤ (Real.log h + 26 * M) ^ 2 := pow_le_pow_left₀ h_le_hyp_6862 h_le_hyp_6234 2
    have h2 := log_sqrt_le_lem_10 h_step_hyp_26740
    have e : (Real.log h + 26 * M) ^ 2 + (Real.log h - 26 * M) ^ 2 = 2 * Real.log h ^ 2 + 1352 * M ^ 2 := by ring
    have t := sq_nonneg (Real.log h - 26 * M)
    linarith
  have h_step_hyp_48874 : C * artinGaloisDef_1328 * Z ^ 20 ≤ |C| * Z ^ 21 := by
    calc C * artinGaloisDef_1328 * Z ^ 20 ≤ |C * artinGaloisDef_1328 * Z ^ 20| := le_abs_self _
      _ = |C| * |artinGaloisDef_1328| * Z ^ 20 := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Z ^ 20)]
      _ ≤ |C| * Z * Z ^ 20 := by gcongr
      _ = |C| * Z ^ 21 := by ring
  have h_le_hyp_6728 : 0 ≤ Λ ^ 2 := sq_nonneg _
  have h_eq_hyp_5526 : C * artinGaloisDef_1328 * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by
    calc C * artinGaloisDef_1328 * Z ^ 20 * Λ ^ 2 ≤ |C| * Z ^ 21 * Λ ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_48874 h_le_hyp_6728
      _ ≤ |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) := by gcongr
  have hsq : Z ^ 50 ≤ Real.sqrt h := by
    refine Real.le_sqrt_of_sq_le ?_
    calc (Z ^ 50) ^ 2 = Z ^ 100 := by ring
      _ ≤ Z ^ (10 * m + 100) := pow_le_pow_right₀ val_fld_588 (by omega)
      _ ≤ h := hh
  have val_fld_5594 : 0 ≤ |C| := abs_nonneg C
  have h_abs_le_hyp_204 : 64 * |C| * Z ^ 21 ≤ Z ^ 50 := by
    have : 64 * |C| ≤ Z ^ 29 := by
      calc 64 * |C| ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 29 := pow_le_pow_right₀ val_fld_588 (by omega)
    calc 64 * |C| * Z ^ 21 ≤ Z ^ 29 * Z ^ 21 := by gcongr
      _ = Z ^ 50 := by ring
  have h_coeff_eq_hyp_48 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt infPlaceFinPlaceDiscrDef.le
  have h_lt_hyp_1576 : |C| * Z ^ 21 * (32 * Real.sqrt h) ≤ h / 2 := by
    have h_ne_zero_hyp_1960 : 0 ≤ Real.sqrt h := Real.sqrt_nonneg h
    have : 64 * |C| * Z ^ 21 * Real.sqrt h ≤ Real.sqrt h * Real.sqrt h :=
      mul_le_mul_of_nonneg_right (le_trans h_abs_le_hyp_204 hsq) h_ne_zero_hyp_1960
    have e : |C| * Z ^ 21 * (32 * Real.sqrt h) = (64 * |C| * Z ^ 21 * Real.sqrt h) / 2 := by ring
    rw [e]
    linarith
  have hM2 : Z ^ 21 * M ^ 2 = Z ^ (2 * m + 23) := by rw [hM]; ring
  have h_eq_hyp_6070 : Z ^ (2 * m + 24) ≤ h :=
    le_trans (pow_le_pow_right₀ val_fld_588 (by omega)) hh
  have h_le_hyp_8852 : Z ≤ Z ^ (2 * m + 24) := by
    calc Z = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ (2 * m + 24) := pow_le_pow_right₀ val_fld_588 (by omega)
  have deriv_coeff_nat_deg_le_lem_6 : Z ^ (2 * m + 24) = Z * Z ^ (2 * m + 23) := by ring
  have hP0 : 0 ≤ Z ^ (2 * m + 23) := by positivity
  have h_abs_hyp_106 : |C| * Z ^ 21 * (1352 * M ^ 2) + 10 ≤ h / 2 := by
    have e : |C| * Z ^ 21 * (1352 * M ^ 2) = 1352 * |C| * Z ^ (2 * m + 23) := by
      rw [← hM2]; ring
    rw [e]
    have h_abs_hyp_64 : 5408 * |C| * Z ^ (2 * m + 23) ≤ Z * Z ^ (2 * m + 23) :=
      mul_le_mul_of_nonneg_right (by linarith) hP0
    rw [← deriv_coeff_nat_deg_le_lem_6] at h_abs_hyp_64
    linarith
  have e : |C| * Z ^ 21 * (32 * Real.sqrt h + 1352 * M ^ 2) =
      |C| * Z ^ 21 * (32 * Real.sqrt h) + |C| * Z ^ 21 * (1352 * M ^ 2) := by ring
  linarith
  
end ArtinDedekindLSeries
