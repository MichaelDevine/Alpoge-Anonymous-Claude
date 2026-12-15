module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972

theorem log_le_lem_1122 {T artinGaloisDef_1328 R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ artinGaloisDef_1328) (h_card_hyp_30 : artinGaloisDef_1328 ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (h_step_hyp_13298 : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (artinGaloisDef_1328 * R + 2 * δ)) :
    nb * (artinGaloisDef_1328 * R * Real.log (2 * R / δ)) + nb * (artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ≤ artinGaloisDef_1328 * T ^ 3 := by
  have val_fld_2864 : 0 < T := by linarith
  have prop_fld_1244 : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ artinGaloisDef_1328 := by linarith
  have h_ne_zero_hyp_1982 : 0 ≤ nb := by linarith
  have h_le_hyp_5410 : nb ≤ T := by nlinarith
  have h_le_hyp_13592 : artinGaloisDef_1328 ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) h_card_hyp_30
  have h_mem_hyp_3950 : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have h_le_hyp_4968 : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right h_le_hyp_5410 prop_fld_1244.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ artinGaloisDef_1328 * R := by nlinarith
    have h2 : artinGaloisDef_1328 * R ≤ nb * (artinGaloisDef_1328 * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * artinGaloisDef_1328 * T := by
    rw [hS]
    have h1 : nb * (artinGaloisDef_1328 * R) ≤ artinGaloisDef_1328 * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have h_le_hyp_2010 : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ prop_fld_1244]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have h_step_hyp_37910 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) prop_fld_1244.le)
  have h_log_le_hyp_140 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg h_le_hyp_2010
  have h_le_hyp_4022 : 0 ≤ Real.log (2 * S / δ) := le_trans h_log_le_hyp_140 h_step_hyp_37910
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ prop_fld_1244]
    have h4 : 4 * artinGaloisDef_1328 ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, h_mem_hyp_3950, mul_one]
    rw [e]
    nlinarith
  have h_log_le_hyp_570 : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have h_le_hyp_7788 : 0 < √T := Real.sqrt_pos.mpr val_fld_2864
  have h_log_height_hyp_12 : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt val_fld_2864.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos h_le_hyp_7788
    linarith
  have h_eq_hyp_5498 : 40 * artinGaloisDef_1328 ≤ √T := by
    rw [Real.le_sqrt (by positivity) val_fld_2864.le]
    have h_dvd_hyp_98 : (1600 : ℝ) ≤ artinGaloisDef_1328 ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ artinGaloisDef_1328 ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : artinGaloisDef_1328 ^ 10 = artinGaloisDef_1328 ^ 2 * artinGaloisDef_1328 ^ 8 := by ring
    nlinarith [sq_nonneg artinGaloisDef_1328]
  have val_fld_4048 : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (artinGaloisDef_1328 * R * Real.log (2 * R / δ)) ≤ nb * (artinGaloisDef_1328 * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) h_step_hyp_37910 h_log_le_hyp_140
      (by positivity)) h_ne_zero_hyp_1982
  have hB : nb * (artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ≤ T * (artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * T) * (10 * √T)) :=
    mul_le_mul h_le_hyp_5410 (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) val_fld_4048 h_le_hyp_4022 (by positivity))
      (by positivity) val_fld_2864.le
  have h_step_hyp_3238 : √T * √T = T := Real.mul_self_sqrt val_fld_2864.le
  have hC : 2 * (T * (artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * T) * (10 * √T))) ≤ artinGaloisDef_1328 * T ^ 3 := by
    have e : 2 * (T * (artinGaloisDef_1328 * (2 * artinGaloisDef_1328 * T) * (10 * √T))) = artinGaloisDef_1328 * T ^ 2 * ((40 * artinGaloisDef_1328) * √T) := by ring
    rw [e]
    have h1 : (40 * artinGaloisDef_1328) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right h_eq_hyp_5498 h_le_hyp_7788.le
    rw [h_step_hyp_3238] at h1
    have : artinGaloisDef_1328 * T ^ 2 * ((40 * artinGaloisDef_1328) * √T) ≤ artinGaloisDef_1328 * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem core_arithmetic_le_lem_4430 {T artinGaloisDef_1328 ε K nb δ CoreArithmeticNs2740 : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ artinGaloisDef_1328) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (h_ne_zero_hyp_1982 : 0 ≤ nb) (h_le_hyp_5410 : nb ≤ T) (hδ : δ = 1 / T ^ 2) (h_le_hyp_4048 : 0 ≤ CoreArithmeticNs2740)
    (hS2 : CoreArithmeticNs2740 ≤ 2 * (artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √CoreArithmeticNs2740 + nb * δ + 4 * nb * δ ≤ 4 * artinGaloisDef_1328 * (ε + 1 / T) * √K := by
  have val_fld_2864 : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have h_le_hyp_8222 : δ = t ^ 2 := by rw [hδ, ht]; ring
  have h_le_hyp_5612 : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one val_fld_2864]; exact h_le_hyp_5410
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have h_le_hyp_5822 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have h_le_hyp_4968 : nb * δ ≤ t := by
    rw [h_le_hyp_8222]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have h_le_hyp_15010 : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [h_le_hyp_8222]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos matrix_linear_exists_lem_1318 3]
  have hsq : √CoreArithmeticNs2740 ≤ 2 * artinGaloisDef_1328 * ε * √K + 2 * t := by
    have h_cont_hyp_52 : CoreArithmeticNs2740 ≤ (2 * artinGaloisDef_1328 * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * artinGaloisDef_1328 * ε * √K + 2 * t) ^ 2 =
          4 * artinGaloisDef_1328 ^ 2 * ε ^ 2 * √K ^ 2 + 8 * artinGaloisDef_1328 * ε * √K * t + 4 * t ^ 2 := by ring
      rw [h_le_hyp_5822] at e
      rw [e]
      have h1 : 2 * (artinGaloisDef_1328 + 1) ^ 2 * ε ^ 2 * K ≤ 4 * artinGaloisDef_1328 ^ 2 * ε ^ 2 * K := by
        have : 2 * (artinGaloisDef_1328 + 1) ^ 2 ≤ 4 * artinGaloisDef_1328 ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * artinGaloisDef_1328 * ε * √K * t := by positivity
      linarith
    calc √CoreArithmeticNs2740 ≤ √((2 * artinGaloisDef_1328 * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt h_cont_hyp_52
      _ = 2 * artinGaloisDef_1328 * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * artinGaloisDef_1328 * ε * √K + 7 * t ≤ 4 * artinGaloisDef_1328 * (ε + t) * √K := by
    have e : 4 * artinGaloisDef_1328 * (ε + t) * √K = 4 * artinGaloisDef_1328 * ε * √K + 4 * artinGaloisDef_1328 * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * artinGaloisDef_1328 * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * artinGaloisDef_1328 * √K * t := by
      have : (7 : ℝ) ≤ 4 * artinGaloisDef_1328 * √K := by nlinarith
      nlinarith
    linarith
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs202.CoreArithmeticNs3972
