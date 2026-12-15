module

public import Mathlib

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs3094

theorem core_arithmetic_prop_of_log_lem_12 {d artinGaloisDef_1328 submoduleAbsDef_18 matrixDetMatrixDef_18 e₁ e G Λ M S₀ AbelianHeightsNs252 S : ℝ} (core_arithmetic_eq_lem_3242 : 1 ≤ d) (hdc : d ≤ artinGaloisDef_1328) (hcM : artinGaloisDef_1328 ≤ M)
    (hR1 : 1 ≤ submoduleAbsDef_18) (h_step_hyp_16080 : submoduleAbsDef_18 ≤ M) (hB0 : 0 ≤ matrixDetMatrixDef_18) (h_card_le_hyp_130 : matrixDetMatrixDef_18 ≤ M) (he₁ : 0 < e₁) (h_le_hyp_11430 : e₁ ≤ 1)
    (h_le_hyp_12548 : 1 ≤ e₁ * M ^ 3) (he : 0 < e) (he1 : e ≤ 1) (h_mem_hyp_2276 : 1 ≤ e * M) (h_ne_zero_hyp_1506 : 0 ≤ G) (h_finrank_le_hyp_18 : G ≤ M) (hM : 100 ≤ M)
    (hΛ : M ^ 20 ≤ Λ) (h_eq_hyp_2056 : S₀ = d * (submoduleAbsDef_18 + 2))
    (h_eq_hyp_7448 : AbelianHeightsNs252 = d * matrixDetMatrixDef_18 + artinGaloisDef_1328 * d * S₀ * Real.log (2 * S₀ / e₁)) (hS : S = 2 * S₀ + G + 2 * e) :
    d * (8 * S₀ * d ^ 3 * AbelianHeightsNs252) / e ^ 3 ≤ Λ ∧
      d * (AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e)) / (e ^ 2 / (8 * S) * Λ) ≤ 1 / 2 := by
  have hM1 : 1 ≤ M := by linarith
  have prop_fld_1538 : 0 < M := by linarith
  have core_arithmetic_exists_lem_828 : 0 ≤ d := by linarith
  have h_dvd_hyp_248 : d ≤ M := hdc.trans hcM
  have hc0 : 0 ≤ artinGaloisDef_1328 := by linarith
  have h_le_hyp_472 : 0 < S₀ := by rw [h_eq_hyp_2056]; positivity
  have h_le_hyp_1340 : S₀ ≤ 3 * M ^ 2 := by rw [h_eq_hyp_2056]; nlinarith
  have h_le_hyp_7364 : e₁⁻¹ ≤ M ^ 3 := by
    rw [inv_eq_one_div, div_le_iff₀ he₁]; linarith [mul_comm e₁ (M ^ 3)]
  have h_eq_hyp_2712 : e⁻¹ ≤ M := by
    rw [inv_eq_one_div, div_le_iff₀ he]; linarith [mul_comm e M]
  have h_le_hyp_4942 : 0 ≤ e⁻¹ := inv_nonneg.2 he.le
  have polynomial_rings_eq_lem_1442 : 0 < 2 * S₀ / e₁ := by positivity
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * S₀ / e₁) := Real.log_nonneg (by rw [le_div_iff₀ he₁]; nlinarith)
  have hq : 2 * S₀ / e₁ ≤ 6 * M ^ 5 := by
    rw [div_eq_mul_inv]
    calc 2 * S₀ * e₁⁻¹ ≤ (2 * (3 * M ^ 2)) * M ^ 3 :=
          mul_le_mul (by linarith) h_le_hyp_7364 (inv_nonneg.2 he₁.le) (by positivity)
      _ = 6 * M ^ 5 := by ring
  have diff_on_diff_exists_lem_8 : Real.log (2 * S₀ / e₁) ≤ 6 * M ^ 5 := by
    have := Real.log_le_sub_one_of_pos polynomial_rings_eq_lem_1442; linarith
  have h_le_hyp_5970 : 0 ≤ AbelianHeightsNs252 := by rw [h_eq_hyp_7448]; positivity
  have h_le_hyp_796 : AbelianHeightsNs252 ≤ 19 * M ^ 9 := by
    rw [h_eq_hyp_7448]
    have h1 : d * matrixDetMatrixDef_18 ≤ M * M := mul_le_mul h_dvd_hyp_248 h_card_le_hyp_130 hB0 prop_fld_1538.le
    have h2 : artinGaloisDef_1328 * d * S₀ * Real.log (2 * S₀ / e₁) ≤ M * M * (3 * M ^ 2) * (6 * M ^ 5) :=
      mul_le_mul (mul_le_mul (mul_le_mul hcM h_dvd_hyp_248 core_arithmetic_exists_lem_828 prop_fld_1538.le) h_le_hyp_1340 h_le_hyp_472.le (by positivity)) diff_on_diff_exists_lem_8 h_log_le_hyp_998
        (by positivity)
    have h3 : M * M ≤ M ^ 9 := by
      rw [← pow_two]; exact pow_le_pow_right₀ hM1 (by norm_num)
    have h4 : M * M * (3 * M ^ 2) * (6 * M ^ 5) = 18 * M ^ 9 := by ring
    linarith
  constructor
  · have hnum : d * (8 * S₀ * d ^ 3 * AbelianHeightsNs252) ≤ M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9)) :=
      mul_le_mul h_dvd_hyp_248 (mul_le_mul (mul_le_mul (by linarith) (pow_le_pow_left₀ core_arithmetic_exists_lem_828 h_dvd_hyp_248 3) (by positivity)
        (by positivity)) h_le_hyp_796 h_le_hyp_5970 (by positivity)) (by positivity) prop_fld_1538.le
    have h_le_hyp_1754 : (456 : ℝ) ≤ M ^ 2 := by nlinarith
    calc d * (8 * S₀ * d ^ 3 * AbelianHeightsNs252) / e ^ 3 = d * (8 * S₀ * d ^ 3 * AbelianHeightsNs252) * e⁻¹ ^ 3 := by
          rw [div_eq_mul_inv, inv_pow]
      _ ≤ (M * (8 * (3 * M ^ 2) * M ^ 3 * (19 * M ^ 9))) * M ^ 3 :=
          mul_le_mul hnum (pow_le_pow_left₀ h_le_hyp_4942 h_eq_hyp_2712 3) (by positivity) (by positivity)
      _ = 456 * M ^ 18 := by ring
      _ ≤ M ^ 2 * M ^ 18 := mul_le_mul_of_nonneg_right h_le_hyp_1754 (by positivity)
      _ = M ^ 20 := by ring
      _ ≤ Λ := hΛ
  · have h_le_hyp_6800 : M ≤ M ^ 2 := by nlinarith
    have hSM : S ≤ 8 * M ^ 2 :=     by rw [hS]; linarith
    have hS0 : 0 < S := by rw [hS]; positivity
    have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
    have h_step_hyp_6958 : 2 * S / e ≤ 16 * M ^ 3 := by
      rw [div_eq_mul_inv]
      calc 2 * S * e⁻¹ ≤ (2 * (8    * M ^ 2)) * M := mul_le_mul (by linarith) h_eq_hyp_2712 h_le_hyp_4942 (by positivity)
        _ = 16 * M ^ 3 := by ring
    have h_le_hyp_8932 : 0 ≤ 2 * S / e := by positivity
    have h_mem_hyp_1054 : artinGaloisDef_1328 * S * (2 * S / e) ≤ M * (8 * M ^ 2) * (16 * M ^ 3) :=
      mul_le_mul (mul_le_mul hcM    hSM hS0.le prop_fld_1538.le) h_step_hyp_6958 h_le_hyp_8932 (by positivity)
    have val_fld_5206 : G ≤ M ^ 9 := h_finrank_le_hyp_18.trans (le_self_pow₀ hM1 (by norm_num))
    have h_log_lt_hyp_42 : M ^ 6 ≤ M ^ 9 := pow_le_pow_right₀ hM1 (by norm_num)
    have core_arithmetic_prop_lem_2620 : AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e) ≤ 148 * M ^ 9 := by nlinarith
    have h_eq_zero_hyp_18 : 0 ≤ AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e) := by positivity
    have hA : d * (AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e)) ≤ M * (148 * M ^ 9) := mul_le_mul h_dvd_hyp_248 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 prop_fld_1538.le
    have h_eq_hyp_192 : (2 * 9472 : ℝ) ≤ M ^ 6 := by
      have : (100 : ℝ) ^ 6 ≤ M ^    6 := pow_le_pow_left₀ (by norm_num) hM 6
      linarith
    have key : d * (AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2 ≤ Λ / 2 := by
      calc d * (AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e)) * (8 * S) * e⁻¹ ^ 2
          ≤ (M * (148 * M ^ 9))     * (8 * (8 * M ^ 2)) * M ^ 2 :=
            mul_le_mul (mul_le_mul  hA (by linarith) (by positivity) (by positivity))
              (pow_le_pow_left₀     h_le_hyp_4942 h_eq_hyp_2712 2) (by positivity) (by positivity)
        _ = 9472 * M ^ 14 := by     ring
        _ ≤ M ^ 6 * M ^ 14 / 2 :=   by
          have := mul_le_mul_of_nonneg_right h_eq_hyp_192 (pow_pos prop_fld_1538 14).le
          linarith
        _ = M ^ 20 / 2 := by ring
        _ ≤ Λ / 2 := by linarith
    have h_eq_hyp_9148 : e ≠ 0 := he.ne'
    have h_nonempty_hyp_44 : S ≠ 0 := hS0.ne'
    rw [div_le_iff₀ (by positivity)]
    have hk : 0 ≤ e ^ 2 / (8 * S)   := by positivity
    generalize d * (AbelianHeightsNs252 + G + artinGaloisDef_1328 * S * (2 * S / e)) = A at key ⊢
    have coreArithmeticDef_2274 : A = A * (8 * S) * e⁻¹ ^ 2 * (e ^ 2 / (8 * S)) := by
      field_simp
    calc A = A * (8 * S) * e⁻¹ ^    2 * (e ^ 2 / (8 * S)) := coreArithmeticDef_2274
      _ ≤ (Λ / 2) * (e ^ 2 / (8     * S)) := mul_le_mul_of_nonneg_right key hk
      _ = 1 / 2 * (e ^ 2 / (8 *     S) * Λ) := by ring

end ArtinDedekindLSeries.ArtinGaloisNs36.CoreArithmeticNs3094
