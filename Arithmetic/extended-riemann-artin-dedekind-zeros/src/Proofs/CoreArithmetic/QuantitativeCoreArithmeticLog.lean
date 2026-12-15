module
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe640
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogLe460
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
namespace CoreArithmeticNs1926

theorem core_arithmetic_prop_of_log_lem_34 {S G L l B Q Λ k R d artinGaloisDef_1328 : ℝ} (hS : 100 ≤ S) (h_step_hyp_57512 : S ^ 50 ≤ G) (hΛ : G ^ 1000 ≤ Λ)
    (h_finrank_le_hyp_28 : L ^ 40 ≤ S) (hL : 2 ≤ L) (schemes_curves_mem_lem_272 : 1 ≤ k) (h_lt_hyp_880 : k ≤ L ^ 2) (hR1 : 1 ≤ R)
    (hR : R ≤ 100 * l * L ^ 2 + 4) (val_fld_1682 : 1 ≤ l) (h_eq_hyp_7112 : l ^ 2 ≤ G) (hB : B ≤ l * S) (hQ : 1 ≤ Q)
    (h_log_hyp_64 : Real.log Q ≤ S ^ (1 / 4 : ℝ)) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (h_le_hyp_6038 : artinGaloisDef_1328 ^ 10 ≤ S) :
    (k + 1) * (d * (4 * (k * R + 1) * (artinGaloisDef_1328 / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) ≤ (S ^ 9)⁻¹ := by
  have hS1 : 1 ≤ S := by linarith
  have h_abs_ne_zero_hyp_2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num)).trans h_step_hyp_57512
  have h_le_hyp_64 : 100 ≤ G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_ne_zero_hyp_1506 : 0 ≤ G := by linarith
  have val_fld_5668 : 1 ≤ L := by linarith
  have h_eq_hyp_4060 : L ≤ G := ((le_self_pow₀ val_fld_5668 (by norm_num)).trans h_finrank_le_hyp_28).trans h_abs_ne_zero_hyp_2
  have h_le_hyp_13942 : l ≤ G := (le_self_pow₀ val_fld_1682 (by norm_num)).trans h_eq_hyp_7112
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have h_step_hyp_14068 : 0 ≤ R := by linarith
  have h_ne_zero_hyp_608 : 0 ≤ l := by linarith
  have val_fld_4718 : G ^ 2 = G * G := by ring
  have h_step_hyp_642 : k ≤ G ^ 2 := h_lt_hyp_880.trans (pow_le_pow_left₀ (by linarith) h_eq_hyp_4060 2)
  have h_step_hyp_45838 : l * L ^ 2 ≤ G ^ 3 := by
    have h1 : L ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (by linarith) h_eq_hyp_4060 2
    calc l * L ^ 2 ≤ G * G ^ 2 := mul_le_mul h_le_hyp_13942 h1 (by positivity) h_ne_zero_hyp_1506
      _ = G ^ 3 := by ring
  have val_fld_4290 : 1 ≤ G ^ 3 := one_le_pow₀ val_fld_2938
  have h_le_hyp_288 : 10000 ≤ G ^ 2 := by
    have h := mul_le_mul h_le_hyp_64 h_le_hyp_64 (by norm_num) h_ne_zero_hyp_1506
    linarith
  have h_eq_hyp_8782 : R ≤ G ^ 5 := by
    have h := mul_le_mul_of_nonneg_right h_le_hyp_288 (by positivity : (0 : ℝ) ≤ G ^ 3)
    have h5 : G ^ 5 = G ^ 2 * G ^ 3 := by ring
    rw [h5]; linarith
  have hK1 : 1 ≤ k * R + 1 := by have := mul_nonneg core_arithmetic_exists_lem_758 h_step_hyp_14068; linarith
  have hK0 : 0 ≤ k * R + 1 := by linarith
  have hKG : k * R + 1 ≤ G ^ 8 := by
    have h7 : k * R ≤ G ^ 7 := by
      calc k * R ≤ G ^ 2 * G ^ 5 := mul_le_mul h_step_hyp_642 h_eq_hyp_8782 h_step_hyp_14068 (by positivity)
        _ = G ^ 7 := by ring
    have h_dvd_hyp_98 : G ^ 8 = G * G ^ 7 := by ring
    have h_le_hyp_8394 : 1 ≤ G ^ 7 := one_le_pow₀ val_fld_2938
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 7)
    rw [h_dvd_hyp_98]; linarith
  have h_le_hyp_13514 : k + 1 ≤ G ^ 3 := by
    have h3 : G ^ 3 = G * G ^ 2 := by ring
    have h21 : 1 ≤ G ^ 2 := one_le_pow₀ val_fld_2938
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 2)
    rw [h3]; linarith
  have h_log_le_hyp_1098 : l * B ≤ G ^ 2 := by
    calc l * B ≤ l * (l * S) := mul_le_mul_of_nonneg_left hB h_ne_zero_hyp_608
      _ = l ^ 2 * S := by ring
      _ ≤ G * G := mul_le_mul h_eq_hyp_7112 h_abs_ne_zero_hyp_2 (by linarith) h_ne_zero_hyp_1506
      _ = G ^ 2 := by ring
  have hX : k * (l * B) ≤ G ^ 4 := by
    calc k * (l * B) ≤ k * G ^ 2 := mul_le_mul_of_nonneg_left h_log_le_hyp_1098 core_arithmetic_exists_lem_758
      _ ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_642 (by positivity)
      _ = G ^ 4 := by ring
  have h_log_hyp_282 : Real.log (2 * k * (k * R + 1)) ≤ G ^ 11 := by
    have hpos : 0 ≤ 2 * k * (k * R + 1) := by positivity
    have hb : 2 * k * (k * R + 1) ≤ G ^ 11 := by
      have h_step_hyp_48100 : k * (k * R + 1) ≤ G ^ 10 := by
        calc k * (k * R + 1) ≤ G ^ 2 * G ^ 8 := mul_le_mul h_step_hyp_642 hKG hK0 (by positivity)
          _ = G ^ 10 := by ring
      calc 2 * k * (k * R + 1) = 2 * (k * (k * R + 1)) := by ring
        _ ≤ G * G ^ 10 := mul_le_mul (by linarith) h_step_hyp_48100 (by positivity) h_ne_zero_hyp_1506
        _ = G ^ 11 := by ring
    exact (Real.log_le_self hpos).trans hb
  have h_log_le_hyp_472 : Real.log Q ≤ G := by
    have h : S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_log_le_hyp_1096 : Real.log k ≤ G ^ 2 := (Real.log_le_self core_arithmetic_exists_lem_758).trans h_step_hyp_642
  have hY : Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k ≤ G ^ 12 := by
    have h_step_hyp_40434 : G ≤ G ^ 11 := le_self_pow₀ val_fld_2938 (by norm_num)
    have h_le_hyp_1966 : G ^ 2 ≤ G ^ 11 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have h12 : G ^ 12 = G * G ^ 11 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (3 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 11)
    rw [h12]; linarith
  have hK2 : (k * R + 1) ^ 2 ≤ G ^ 16 := by
    calc (k * R + 1) ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ hK0 hKG 2
      _ = G ^ 16 := by ring
  have IsConvexMeasureExistsPred82 : k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 29 := by
    have h1 : (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k) ≤ G ^ 28 := by
      calc _ ≤ (k * R + 1) ^ 2 * G ^ 12 := mul_le_mul_of_nonneg_left hY (by positivity)
        _ ≤ G ^ 16 * G ^ 12 := mul_le_mul_of_nonneg_right hK2 (by positivity)
        _ = G ^ 28 := by ring
    have h4 : G ^ 4 ≤ G ^ 28 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
    have h_step_hyp_53966 : G ^ 29 = G * G ^ 28 := by ring
    have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ G) (by positivity : (0 : ℝ) ≤ G ^ 28)
    rw [h_step_hyp_53966]; linarith
  have hN : (k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) +
      (k * R + 1) ^ 2 * (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))
      ≤ 8000 * G ^ 56 := by
    have hA : 2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k)) ≤ 2000 * G ^ 45 := by
      calc _ ≤ 2000 * (k * R + 1) ^ 2 * G ^ 29 := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 (by positivity)
        _ ≤ 2000 * G ^ 16 * G ^ 29 := by gcongr
        _ = 2000 * G ^ 45 := by ring
    have hA' : 4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
        (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))) ≤ 8000 * G ^ 53 := by
      calc _ ≤ 4 * (k * R + 1) * (2000 * G ^ 45) := mul_le_mul_of_nonneg_left hA (by positivity)
        _ ≤ 4 * G ^ 8 * (2000 * G ^ 45) := by gcongr
        _ = 8000 * G ^ 53 := by ring
    calc _ ≤ (k + 1) * (8000 * G ^ 53) := mul_le_mul_of_nonneg_left hA' (by positivity)
      _ ≤ G ^ 3 * (8000 * G ^ 53) := by gcongr
      _ = 8000 * G ^ 56 := by ring
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_lt_hyp_38 : 0 < S ^ 9 := by positivity
  have h_mem_hyp_1054 : artinGaloisDef_1328 ≤ S := by
    rcases le_or_gt artinGaloisDef_1328 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h_le_hyp_6038
  have hc0 : 0 ≤ artinGaloisDef_1328 := core_arithmetic_exists_lem_828.trans hdc
  have polyCoeffSumDef_2 : d * artinGaloisDef_1328 / 1000 ≤ G ^ 2 := by
    have h1 : d * artinGaloisDef_1328 ≤ S * S := mul_le_mul (hdc.trans h_mem_hyp_1054) h_mem_hyp_1054 hc0 (by linarith)
    have h2 : S * S ≤ G ^ 2 := by
      rw [sq]; exact mul_le_mul h_abs_ne_zero_hyp_2 h_abs_ne_zero_hyp_2 (by linarith) h_ne_zero_hyp_1506
    have h3 : 0 ≤ d * artinGaloisDef_1328 := mul_nonneg core_arithmetic_exists_lem_828 hc0
    linarith
  have hfin : G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ Λ := by
    have h_eq_hyp_32 : S ^ 9 ≤ G ^ 9 := pow_le_pow_left₀ (by linarith) h_abs_ne_zero_hyp_2 9
    have h_le_hyp_10790 : 8000 ≤ G ^ 2 := by linarith
    calc G ^ 2 * (8000 * G ^ 56) * S ^ 9 ≤ G ^ 2 * (G ^ 2 * G ^ 56) * G ^ 9 := by gcongr
      _ = G ^ 69 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
      _ ≤ Λ := hΛ
  have h_le_hyp_9722 : 0 ≤ d * artinGaloisDef_1328 / 1000 := by have := mul_nonneg core_arithmetic_exists_lem_828 hc0; linarith
  have key : d * artinGaloisDef_1328 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ G ^ 2 * (8000 * G ^ 56) := by
    rcases le_total 0 ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) with h | h
    · exact mul_le_mul polyCoeffSumDef_2 hN h (by positivity)
    · have h1 : d * artinGaloisDef_1328 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_9722 h
      have h2 : 0 ≤ G ^ 2 * (8000 * G ^ 56) := by positivity
      linarith
  have hrw : (k + 1) * (d * (4 * (k * R + 1) * (artinGaloisDef_1328 / 1000 * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ) =
      d * artinGaloisDef_1328 / 1000 * ((k + 1) * (4 * (k * R + 1) * (2000 * (k * R + 1) ^ 2 * (k * (l * B) + (k * R + 1) ^ 2 *
      (Real.log (2 * k * (k * R + 1)) + Real.log Q + Real.log k))))) / Λ := by ring
  rw [hrw, div_le_iff₀ h_le_hyp_6862, inv_mul_eq_div, le_div_iff₀ h_lt_hyp_38]
  calc _ ≤ G ^ 2 * (8000 * G ^ 56) * S ^ 9 := mul_le_mul_of_nonneg_right key h_lt_hyp_38.le
    _ ≤ Λ := hfin

theorem log_le_lem_522 {S L l a lq k R d artinGaloisDef_1328 : ℝ} (hS : 100 ≤ S) (hL : 2 ≤ L) (h_finrank_le_hyp_28 : L ^ 42 ≤ S) (hl : S ^ 60 ≤ l)
    (h_log_le_hyp_950 : Real.log l ≤ L) (ha0 : 0 ≤ a) (ha : a ≤ 4 * S ^ (-(1 / 2) : ℝ)) (polynomial_rings_eq_lem_1442 : 0 ≤ lq)
    (hq : lq ≤ S ^ (1 / 4 : ℝ)) (prop_fld_1940 : 3 ≤ k) (h_lt_hyp_880 : k ≤ L ^ 2) (hR1 : 1 ≤ R) (hR : R ≤ 100 * l * L ^ 2 + 4)
    (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (prop_fld_2202 : artinGaloisDef_1328 ≤ L) :
    (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) + artinGaloisDef_1328 * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R)) /
      (k * l) ≤ l * L ^ 42 := by
  have h_le_hyp_7432 : L ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) h_finrank_le_hyp_28
  have h0 := AnalyticZeroFree.log_le_lem_460 hS hL h_le_hyp_7432 hl h_log_le_hyp_950 ha0 ha polynomial_rings_eq_lem_1442 hq prop_fld_1940 h_lt_hyp_880 hR1 hR
  have val_fld_1682 : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hl
  have artin_galois_exists_lem_838 : 0 < k * l := by positivity
  rw [div_le_iff₀ artin_galois_exists_lem_838] at h0 ⊢
  have hT : 0 ≤ 20 * k ^ 2 * (l * a + 4) * (l + l * a + 4) := by positivity
  have h_eq_hyp_8478 : 36 ≤ 4 * k ^ 2 * R := by nlinarith
  have h_log_hyp_282 : 1 ≤ Real.log (4 * k ^ 2 * R) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have h_log_le_hyp_836 : Real.log (4 * d * k ^ 2 * R) = Real.log (4 * k ^ 2 * R) + Real.log d := by
    rw [show 4 * d * k ^ 2 * R = (4 * k ^ 2 * R) * d by ring, Real.log_mul (by positivity) (by positivity)]
  have h_log_le_hyp_800 : 0 ≤ Real.log d := Real.log_nonneg core_arithmetic_eq_lem_3242
  have h_diff_hyp_84 : Real.log d ≤ L := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hc0 : 0 ≤ artinGaloisDef_1328 := by linarith
  have hA : artinGaloisDef_1328 * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ 2000 * L ^ 2 * Real.log (4 * k ^ 2 * R) := by
    have h1 : artinGaloisDef_1328 * (Real.log (4 * k ^ 2 * R) + Real.log d) ≤ L * (Real.log (4 * k ^ 2 * R) + L) :=
      mul_le_mul prop_fld_2202 (by linarith) (by positivity) (by linarith)
    have h2 : L * Real.log (4 * k ^ 2 * R) ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : L ^ 2 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := le_mul_of_one_le_right (by positivity) h_log_hyp_282
    have h4 : 0 ≤ L ^ 2 * Real.log (4 * k ^ 2 * R) := by positivity
    nlinarith
  have core_arithmetic_exists_lem_758 : 0 ≤ k ^ 3 * R ^ 2 := by positivity
  have hB' : artinGaloisDef_1328 * k ^ 3 * R ^ 2 * Real.log (4 * d * k ^ 2 * R) ≤
      L ^ 2 * (2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by
    rw [h_log_le_hyp_836]
    calc artinGaloisDef_1328 * k ^ 3 * R ^ 2 * (Real.log (4 * k ^ 2 * R) + Real.log d)
        = k ^ 3 * R ^ 2 * (artinGaloisDef_1328 * (Real.log (4 * k ^ 2 * R) + Real.log d)) := by ring
      _ ≤ k ^ 3 * R ^ 2 * (2000 * L ^ 2 * Real.log (4 * k ^ 2 * R)) := mul_le_mul_of_nonneg_left hA core_arithmetic_exists_lem_758
      _ = _ := by ring
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hC : lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) ≤
      L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4))) :=
    le_mul_of_one_le_left (mul_nonneg polynomial_rings_eq_lem_1442 hT) hL2
  calc _ ≤ L ^ 2 * (lq * (20 * k ^ 2 * (l * a + 4) * (l + l * a + 4)) +
        2000 * k ^ 3 * R ^ 2 * Real.log (4 * k ^ 2 * R)) := by linarith
    _ ≤ L ^ 2 * (l * L ^ 40 * (k * l)) := mul_le_mul_of_nonneg_left h0 (by positivity)
    _ = l * L ^ 42 * (k * l) := by ring

end CoreArithmeticNs1926
end AnalyticZeroFree.Field.Quantitative
