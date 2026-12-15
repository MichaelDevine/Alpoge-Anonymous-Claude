module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyAbsLe1040
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {sc : CoreArithmeticNs3364}

theorem core_arithmetic_le_lem_5854 (hT : IsTendstoEqPred20 sc) : 1000 * sc.T * sc.e ≤ tendstoDef sc 1 := by
  obtain ⟨val_fld_2864, -, he⟩ := hT
  have val_fld_5822 : (1000 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 4) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) val_fld_2864)
  clear val_fld_2864
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have hsplit : sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ)) := by
    calc sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) := by rw [Real.rpow_one]
      _ = sc.T ^ ((1 : ℝ) + -20) := (Real.rpow_add h_lt_hyp_1728 _ _).symm
      _ = sc.T ^ (-(1 / 3 : ℝ) + -(56 / 3)) := by norm_num
      _ = _ := Real.rpow_add h_lt_hyp_1728 _ _
  have h_step_hyp_47216 : sc.T ^ (-(56 / 3 : ℝ)) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv : sc.T ^ (-1 : ℝ) ≤ 1 / 1000 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) val_fld_5822
  have hpos : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg h_lt_hyp_1728.le _
  unfold tendstoDef
  rw [pow_one]
  calc 1000 * sc.T * sc.e ≤ 1000 * (sc.T * sc.T ^ (-20 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h_lt_hyp_1728.le) (by norm_num)
    _ = 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ))) := by rw [hsplit]
    _ ≤ 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * (1 / 1000)) := by gcongr; linarith
    _ = sc.T ^ (-(1 / 3 : ℝ)) := by ring

theorem core_arithmetic_le_lem_3842 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.prop_fld_2020
  have val_fld_5644 : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 / sc.T ^ 4 * sc.T ^ 4 := by gcongr
    _ = sc.e ^ 4 := by field_simp

theorem core_arithmetic_le_lem_2614 {π L : ℝ} (h0 : 0 ≤ π) (hπ : π ≤ sc.e ^ 4) (hL : π * L ≤ sc.e ^ 4) :
    Real.binEntropy π + π * L ≤ (2 * sc.e) ^ 2 := by
  have he := sc.polynomial_rings_lt_lem_40
  have he1 := sc.zmod_ne_lem_36
  have h_step_hyp_57098 : sc.e ^ 2 ≤ 1 := by nlinarith
  have h_lt_hyp_2108 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hb := abs_le_lem_1040 h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ sc.e ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (sc.e ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = sc.e ^ 3 := by rw [← Real.rpow_natCast sc.e 4, ← Real.rpow_mul he.le]; norm_num
  have h_eq_hyp_1590 : sc.e ^ 3 ≤ sc.e ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (sq_nonneg sc.e)
    nlinarith
  have h_le_hyp_2546 : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_hyp_57098 (sq_nonneg sc.e)
    nlinarith
  nlinarith

theorem core_arithmetic_le_lem_5880 : coreArithmeticDef_620 (sc.τ / 5) sc.T ≤ 2 * sc.e := by
  have he := sc.polynomial_rings_lt_lem_40
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have hc := core_arithmetic_le_lem_3842 (sc := sc)
  have val_fld_5644 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h1 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left val_fld_5644 h_le_hyp_8702.le) hc
  have h2 : sc.τ ≤ sc.e ^ 4 := by nlinarith
  unfold coreArithmeticDef_620
  rw [show 2 * sc.e = √((2 * sc.e) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (core_arithmetic_le_lem_2614 (by positivity) (by linarith) (by nlinarith))

theorem core_arithmetic_le_lem_2454 (hT : IsTendstoEqPred20 sc) : 10 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
  have h_step_hyp_54196 : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_hyp_54196
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_step_hyp_98 : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]; norm_num
  have h_coeff_hyp_12 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [h_step_hyp_98] at h_step_hyp_54196
    exact (not_le.2 hlt) h_step_hyp_54196
  have hu2 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right h_coeff_hyp_12 hu0
  rw [h_step_hyp_98]
  nlinarith

theorem log_le_lem_126 {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_dvd_hyp_186 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ^ 2 ≤ Λ := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = N * (G + 2) := ⟨_, rfl⟩
  rw [← hS']
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_le_hyp_3140 : N ≤ G := by linarith
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_mem_hyp_3072 : 0 < S' := by rw [hS']; positivity
  have h_le_hyp_4098 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_le_hyp_3140 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by rw [le_div_iff₀ he]; nlinarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have diff_on_diff_exists_lem_8 : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨I, hI⟩ : ∃ I, I = N * G + 2000 * N * S' * Real.log (2 * S' / e) := ⟨_, rfl⟩
  rw [← hI]
  have hI0 : 0 ≤ I := by rw [hI]; positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_le_hyp_3140 (by linarith)) (by positivity) (by norm_num)
      have val_fld_4718 : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul h_le_hyp_3140 hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hsq : (e * I) ^ 2 ≤ (16001 * G ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hinner 2
  have h_le_hyp_13034 : (16001 : ℝ) ^ 2 ≤ G ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h_step_hyp_48100 : (16001 * G ^ 5) ^ 2 ≤ G ^ 20 := by
    have e1 : (16001 * G ^ 5) ^ 2 = 16001 ^ 2 * G ^ 10 := by ring
    have e2 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right h_le_hyp_13034 (by positivity)
  have h_step_hyp_26470 : G ^ 20 ≤ Λ * e ^ 2 := by
    have h_eq_hyp_2712 : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 2 = G ^ 20 * (1 / e) ^ 18 := by field_simp <;> ring
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 18 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_eq_hyp_2712)
    have h3 : (G / e) ^ 20 * e ^ 2 ≤ Λ * e ^ 2 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hfin : I ^ 2 * e ^ 2 ≤ Λ * e ^ 2 := by
    have : (e * I) ^ 2 = I ^ 2 * e ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hfin (by positivity)

end ArtinDedekindLSeries.ConvexMeasureNs1482.CoreArithmeticNs1232
