module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1554

theorem core_arithmetic_prop_lem_2768 {o T G σ' k PolynomialRingsNs1248 NF S K Λ h_sum_hyp_298 convex_measure_eq_lem_7126 IsAbsSumIffPred2 sh : ℝ} (c₁ c : ℕ)
    (hT : 100 ≤ T) (h_step_hyp_47444 : T ≤ G) (hσ : 1 ≤ σ') (core_arithmetic_exists_lem_758 : 0 ≤ k) (h_mem_hyp_2636 : k ≤ T) (ho : o = (T ^ (c₁ + 10))⁻¹)
    (h_step_hyp_53190 : 0 ≤ PolynomialRingsNs1248) (h_eq_hyp_1778 : PolynomialRingsNs1248 ≤ T * G ^ 7) (h_le_hyp_11802 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * T + σ' + 4))
    (hS : S = PolynomialRingsNs1248 + NF + G ^ 4 + 2) (hK : K = o ^ 2 / (8 * S + 4 * PolynomialRingsNs1248 + 1))
    (h_sum_le_hyp_126 : 0 ≤ h_sum_hyp_298) (h_sum_hyp_326 : h_sum_hyp_298 ≤ k * (σ' * G ^ 20))
    (h_le_hyp_2736 : convex_measure_eq_lem_7126 = 2 * PolynomialRingsNs1248 * (h_sum_hyp_298 + 2000 * PolynomialRingsNs1248 ^ 2 * (T ^ 2 + Real.log (2 * PolynomialRingsNs1248))))
    (hfH : IsAbsSumIffPred2 = h_sum_hyp_298 + PolynomialRingsNs1248 ^ 2 * T ^ 2 + 2000 * PolynomialRingsNs1248 ^ 2 * (T ^ 2 + Real.log (2 * PolynomialRingsNs1248)))
    (hc : 3 * c₁ + 100 ≤ c) (hΛ : (σ' * G * T) ^ c ≤ Λ)
    (h_coeff_eq_hyp_48 : sh ≤ (T ^ (c₁ + 10))⁻¹ + (T + 1) ^ 2 * (1 + T) / Λ) :
    sh + convex_measure_eq_lem_7126 / (K * Λ) + (IsAbsSumIffPred2 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) < 1 := by
  have val_fld_2864 : 0 < T := by linarith
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have h_le_hyp_11494 : 0 < σ' := by linarith
  set P : ℝ := T ^ (c₁ + 10) with h_step_hyp_30688
  have h_step_hyp_15638 : T ≤ P := le_self_pow₀ (by linarith) (by omega)
  have hP0 : 0 < P := by linarith
  have h_le_hyp_14222 : ∀ a b : ℕ, a ≤ b → G ^ a ≤ G ^ b := fun a b h => pow_le_pow_right₀ val_fld_2938 h
  have h_lt_hyp_2122 : ∀ a : ℕ, 0 < G ^ a := fun a => pow_pos h_ne_zero_hyp_1506 a
  have h_le_hyp_2642 : ∀ a : ℕ, G ^ a ≤ σ' * G ^ a := fun a => le_mul_of_one_le_left (h_lt_hyp_2122 a).le hσ
  have h_step_hyp_642 : k ≤ G := h_mem_hyp_2636.trans h_step_hyp_47444
  have val_fld_650 : 1 ≤ G ^ 8 := one_le_pow₀ val_fld_2938
  have h_le_hyp_1578 : PolynomialRingsNs1248 ≤ G ^ 8 := by
    calc PolynomialRingsNs1248 ≤ T * G ^ 7 := h_eq_hyp_1778
      _ ≤ G * G ^ 7 := mul_le_mul_of_nonneg_right h_step_hyp_47444 (h_lt_hyp_2122 7).le
      _ = G ^ 8 := by ring
  have h_le_hyp_11220 : NF ≤ 6 * σ' * G ^ 2 := by
    have a1 : σ' * T ≤ σ' * G := mul_le_mul_of_nonneg_left h_step_hyp_47444 h_le_hyp_11494.le
    have a2 : σ' ≤ σ' * G := le_mul_of_one_le_right h_le_hyp_11494.le val_fld_2938
    have a3 : 1 ≤ σ' * G := one_le_mul_of_one_le_of_one_le hσ val_fld_2938
    have core_arithmetic_prop_lem_2620 : σ' * T + σ' + 4 ≤ 6 * σ' * G := by linarith
    calc NF ≤ k * (σ' * T + σ' + 4) := hNF
      _ ≤ G * (6 * σ' * G) := mul_le_mul h_step_hyp_642 core_arithmetic_prop_lem_2620 (by positivity) h_ne_zero_hyp_1506.le
      _ = 6 * σ' * G ^ 2 := by ring
  have val_fld_3424 : S ≤ 10 * σ' * G ^ 8 := by
    have h1 := h_le_hyp_14222 2 8 (by norm_num)
    have h2 := h_le_hyp_14222 4 8 (by norm_num)
    have h4 : σ' * G ^ 2 ≤ σ' * G ^ 8 := mul_le_mul_of_nonneg_left h1 h_le_hyp_11494.le
    have h5 := h_le_hyp_2642 8
    rw [hS]
    linarith
  have hS2 : 2 ≤ S := by
    have := (h_lt_hyp_2122 4).le
    rw [hS]
    linarith
  set den : ℝ := 8 * S + 4 * PolynomialRingsNs1248 + 1 with h_step_hyp_42436
  have h_ne_zero_hyp_1164 : 0 < den := by linarith
  have hden : den ≤ 85 * σ' * G ^ 8 := by
    have h5 := h_le_hyp_2642 8
    linarith
  have h_le_hyp_10090 : h_sum_hyp_298 ≤ σ' * G ^ 21 := by
    calc h_sum_hyp_298 ≤ k * (σ' * G ^ 20) := h_sum_hyp_326
      _ ≤ G * (σ' * G ^ 20) := mul_le_mul_of_nonneg_right h_step_hyp_642 (by positivity)
      _ = σ' * G ^ 21 := by ring
  have diff_on_diff_exists_lem_8 : Real.log (2 * PolynomialRingsNs1248) ≤ 2 * G ^ 8 := (Real.log_le_self (by positivity)).trans (by linarith)
  have val_fld_6406 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
  have hL : T ^ 2 + Real.log (2 * PolynomialRingsNs1248) ≤ 3 * G ^ 8 := by
    have := h_le_hyp_14222 2 8 (by norm_num)
    linarith
  have h_le_hyp_630 : PolynomialRingsNs1248 ^ 2 ≤ G ^ 16 := by
    calc PolynomialRingsNs1248 ^ 2 ≤ (G ^ 8) ^ 2 := pow_le_pow_left₀ h_step_hyp_53190 h_le_hyp_1578 2
      _ = G ^ 16 := by ring
  have hW : 2000 * PolynomialRingsNs1248 ^ 2 * (T ^ 2 + Real.log (2 * PolynomialRingsNs1248)) ≤ 6000 * G ^ 24 := by
    calc 2000 * PolynomialRingsNs1248 ^ 2 * (T ^ 2 + Real.log (2 * PolynomialRingsNs1248)) ≤ 2000 * PolynomialRingsNs1248 ^ 2 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ 2000 * G ^ 16 * (3 * G ^ 8) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_le_hyp_630 (by norm_num)) (by positivity)
      _ = 6000 * G ^ 24 := by ring
  have h_le_hyp_15038 : σ' * G ^ 21 ≤ σ' * G ^ 24 := mul_le_mul_of_nonneg_left (h_le_hyp_14222 21 24 (by norm_num)) h_le_hyp_11494.le
  have h_le_hyp_12202 := h_le_hyp_2642 24
  have h_le_hyp_11882 : convex_measure_eq_lem_7126 ≤ 12002 * σ' * G ^ 32 := by
    rw [h_le_hyp_2736]
    have hY : h_sum_hyp_298 + 2000 * PolynomialRingsNs1248 ^ 2 * (T ^ 2 + Real.log (2 * PolynomialRingsNs1248)) ≤ 6001 * σ' * G ^ 24 := by linarith
    calc 2 * PolynomialRingsNs1248 * (h_sum_hyp_298 + 2000 * PolynomialRingsNs1248 ^ 2 * (T ^ 2 + Real.log (2 * PolynomialRingsNs1248))) ≤ 2 * PolynomialRingsNs1248 * (6001 * σ' * G ^ 24) :=
          mul_le_mul_of_nonneg_left hY (by positivity)
      _ ≤ 2 * G ^ 8 * (6001 * σ' * G ^ 24) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12002 * σ' * G ^ 32 := by ring
  have h_le_hyp_6100 : IsAbsSumIffPred2 ≤ 6002 * σ' * G ^ 24 := by
    rw [hfH]
    have h1 : PolynomialRingsNs1248 ^ 2 * T ^ 2 ≤ G ^ 16 * G ^ 2 := mul_le_mul h_le_hyp_630 val_fld_6406 (by positivity) (by positivity)
    have h2 : G ^ 16 * G ^ 2 ≤ σ' * G ^ 24 := by
      calc G ^ 16 * G ^ 2 = G ^ 18 := by ring
        _ ≤ G ^ 24 := h_le_hyp_14222 18 24 (by norm_num)
        _ ≤ σ' * G ^ 24 := h_le_hyp_12202
    linarith
  have h_le_hyp_14684 : 2000 * S * (2 * S / o) = 4000 * S ^ 2 * P := by
    rw [ho, div_inv_eq_mul]; ring
  have h_le_hyp_436 : S ^ 2 ≤ 100 * σ' ^ 2 * G ^ 16 := by
    calc S ^ 2 ≤ (10 * σ' * G ^ 8) ^ 2 := pow_le_pow_left₀ (by linarith) val_fld_3424 2
      _ = 100 * σ' ^ 2 * G ^ 16 := by ring
  have h_exp_hyp_10 : 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16 * P) := by
    have : 4000 * S ^ 2 ≤ 400000 * (σ' ^ 2 * G ^ 16) := by linarith
    calc 4000 * S ^ 2 * P ≤ 400000 * (σ' ^ 2 * G ^ 16) * P := mul_le_mul_of_nonneg_right this hP0.le
      _ = 400000 * (σ' ^ 2 * G ^ 16 * P) := by ring
  set Z : ℝ := σ' ^ 2 * G ^ 32 * P with h_step_hyp_40460
  have h_diff_hyp : 0 ≤ Z := by positivity
  have h_step_hyp_29738 : σ' ≤ σ' ^ 2 := by nlinarith
  have matrix_linear_mem_lem_1776 : σ' * G ^ 32 ≤ Z := by
    calc σ' * G ^ 32 ≤ σ' ^ 2 * G ^ 32 := mul_le_mul_of_nonneg_right h_step_hyp_29738 (h_lt_hyp_2122 32).le
      _ ≤ σ' ^ 2 * G ^ 32 * P := le_mul_of_one_le_right (by positivity) (by linarith)
  have matrix_linear_ne_zero_lem_38 : σ' * G ^ 24 ≤ σ' * G ^ 32 := mul_le_mul_of_nonneg_left (h_le_hyp_14222 24 32 (by norm_num)) h_le_hyp_11494.le
  have matrix_linear_mem_lem_616 : G ^ 20 ≤ σ' * G ^ 32 := (h_le_hyp_14222 20 32 (by norm_num)).trans (h_le_hyp_2642 32)
  have polynomialRingsDef_754 : σ' ^ 2 * G ^ 16 * P ≤ Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_le_hyp_14222 16 32 (by norm_num)) (by positivity)) hP0.le
  have h_step_hyp_52294 : convex_measure_eq_lem_7126 + (IsAbsSumIffPred2 + G ^ 20 + 2000 * S * (2 * S / o)) ≤ 500000 * Z := by
    rw [h_le_hyp_14684]
    linarith
  have h_step_hyp_11766 : 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) ≤ Λ := by
    have hb1 : 1 ≤ σ' * G * T :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hσ val_fld_2938) (by linarith)
    have h1 : (σ' * G * T) ^ (3 * c₁ + 100) ≤ Λ := le_trans (pow_le_pow_right₀ hb1 hc) hΛ
    rw [mul_pow, mul_pow] at h1
    have e1 : σ' ^ 3 ≤ σ' ^ (3 * c₁ + 100) := pow_le_pow_right₀ hσ (by omega)
    have e2 : G ^ 40 ≤ G ^ (3 * c₁ + 100) := h_le_hyp_14222 _ _ (by omega)
    have matrix_linear_eq_lem_9940 : 10 ^ 12 * P ^ 3 ≤ T ^ (3 * c₁ + 100) := by
      have e : T ^ (3 * c₁ + 100) = T ^ 70 * P ^ 3 := by
        rw [h_step_hyp_30688, ← pow_mul, ← pow_add]
        congr 1
        ring
      rw [e]
      have h_le_hyp_13338 : (10 : ℝ) ^ 12 ≤ T ^ 70 :=
        calc (10 : ℝ) ^ 12 ≤ 100 ^ 70 := by norm_num
          _ ≤ T ^ 70 := pow_le_pow_left₀ (by norm_num) hT 70
      exact mul_le_mul_of_nonneg_right h_le_hyp_13338 (by positivity)
    calc 10 ^ 12 * (σ' ^ 3 * G ^ 40 * P ^ 3) = σ' ^ 3 * G ^ 40 * (10 ^ 12 * P ^ 3) := by ring
      _ ≤ σ' ^ (3 * c₁ + 100) * G ^ (3 * c₁ + 100) * T ^ (3 * c₁ + 100) :=
          mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) matrix_linear_eq_lem_9940 (by positivity) (by positivity)
      _ ≤ Λ := h1
  have h_step_hyp_61424 : 0 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by positivity
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) h_step_hyp_11766
  have matrix_linear_mem_lem_1702 : convex_measure_eq_lem_7126 / (K * Λ) + (IsAbsSumIffPred2 + G ^ 20 + 2000 * S * (2 * S / o)) / (K * Λ) ≤ 1 / 100 := by
    rw [← add_div]
    have h_le_hyp_94 : K * Λ = Λ / (den * P ^ 2) := by
      rw [hK, ho]
      field_simp
    rw [h_le_hyp_94, div_div_eq_mul_div, div_le_iff₀ h_le_hyp_6862]
    calc (convex_measure_eq_lem_7126 + (IsAbsSumIffPred2 + G ^ 20 + 2000 * S * (2 * S / o))) * (den * P ^ 2)
        ≤ (500000 * Z) * (den * P ^ 2) := mul_le_mul_of_nonneg_right h_step_hyp_52294 (by positivity)
      _ ≤ (500000 * Z) * (85 * σ' * G ^ 8 * P ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hden (by positivity)) (by positivity)
      _ = 42500000 * (σ' ^ 3 * G ^ 40 * P ^ 3) := by rw [h_step_hyp_40460]; ring
      _ ≤ 1 / 100 * Λ := by linarith
  have h_eq_hyp_8180 : sh ≤ 1 / 50 := by
    have h1 : P⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (T + 1) ^ 2 * (1 + T) / Λ ≤ 1 / 100 := by
      rw [div_le_iff₀ h_le_hyp_6862]
      have h3 : (T + 1) ^ 2 * (1 + T) ≤ 8 * T ^ 3 := by
        have h4 : (T + 1) ^ 3 ≤ (2 * T) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
        calc (T + 1) ^ 2 * (1 + T) = (T + 1) ^ 3 := by ring
          _ ≤ (2 * T) ^ 3 := h4
          _ = 8 * T ^ 3 := by ring
      have h5 : T ^ 3 ≤ σ' ^ 3 * G ^ 40 * P ^ 3 := by
        calc T ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_15638 3
          _ ≤ σ' ^ 3 * G ^ 40 * P ^ 3 :=
            le_mul_of_one_le_left (by positivity)
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hσ) (one_le_pow₀ val_fld_2938))
      linarith
    linarith
  linarith

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs1554
