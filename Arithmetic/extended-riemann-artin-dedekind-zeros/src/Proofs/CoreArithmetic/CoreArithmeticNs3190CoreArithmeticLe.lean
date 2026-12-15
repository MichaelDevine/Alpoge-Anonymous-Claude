module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogSum12

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs50.CoreArithmeticNs3190

open AnalyticZeroFree


theorem core_arithmetic_le_lem_344 {q₀ : ℕ} (hq₀ : 2 ≤ q₀) {A : ℝ} (hA : 1 ≤ A) :
    ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k ∧ (q₀ : ℝ) ^ k ≤ q₀ * A := by
  classical
  have polynomial_rings_eq_lem_774 : (1 : ℝ) < q₀ := by exact_mod_cast hq₀
  have hex : ∃ k : ℕ, A ≤ (q₀ : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt A polynomial_rings_eq_lem_774
    exact ⟨k, hk.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, pow_zero]
    nlinarith
  · obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hlt : ¬ A ≤ (q₀ : ℝ) ^ j := Nat.find_min hex (by omega)
    rw [hj, pow_succ]
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q₀ := by positivity
    nlinarith [not_le.mp hlt]

theorem sqrt_le_lem_172 {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) :
    Real.binEntropy p ≤ 4 * Real.sqrt p := by
  rcases h0.eq_or_lt with hp | hp
  · subst hp; simp
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt h0
  have hs1 : Real.sqrt p ≤ 1 := by
    have := Real.sqrt_le_sqrt (show p ≤ 1 by linarith)
    rwa [Real.sqrt_one] at this
  have mvpoly_poly_submodule_exists_lem_6 : p ≤ Real.sqrt p := by nlinarith
  have key : Real.binEntropy p = p * Real.log p⁻¹ + (1 - p) * Real.log (1 - p)⁻¹ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    simp only [Real.log_inv]
    ring
  rw [key]
  have hA : p * Real.log p⁻¹ ≤ 2 * Real.sqrt p := by
    have hl : Real.log p⁻¹ = 2 * Real.log (Real.sqrt p)⁻¹ := by
      rw [Real.log_inv, Real.log_inv, Real.log_sqrt h0]; ring
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [hl]
    have h1 : p * (2 * Real.log (Real.sqrt p)⁻¹) ≤ p * (2 * ((Real.sqrt p)⁻¹ - 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h3 : p * (Real.sqrt p)⁻¹ = Real.sqrt p := by
      field_simp
      nlinarith [hsq]
    nlinarith
  have hB : (1 - p) * Real.log (1 - p)⁻¹ ≤ p := by
    have h_ne_hyp_374 : 0 < 1 - p := by linarith
    have hle := Real.log_le_sub_one_of_pos (inv_pos.2 h_ne_hyp_374)
    have h4 : (1 - p) * Real.log (1 - p)⁻¹ ≤ (1 - p) * ((1 - p)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hle h_ne_hyp_374.le
    have h3 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp; ring
    linarith
  linarith


theorem sqrt_le_lem_184 {T T' e' p : ℝ} {c₁ cF : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ (2 * c₁ + 10))
    (matrix_linear_eq_zero_lem_1192 : e' = (T' ^ (cF + 3))⁻¹) (hp0 : 0 ≤ p) (hp : p ≤ (T ^ (4 * (4 * c₁ + 16)))⁻¹) :
    2 * T ^ (c₁ + 2) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
        2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) + 2 * T / (2 * T ^ (c₁ + 2)) +
      50 * e' * (1 + T ^ (c₁ + 2)) * Real.sqrt (2 * T) ≤ (T ^ c₁)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  have polynomial_rings_lt_lem_106 : 1 ≤ T ^ c₁ := one_le_pow₀ val_fld_5822
  set D := T ^ c₁ * T with hD
  have hD0 : 0 < D := by positivity
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le polynomial_rings_lt_lem_106 val_fld_5822
  have hΛ : T ^ (c₁ + 2) = D * T := by rw [hD, pow_add]; ring
  have h_eq_hyp_3430 : T' = D ^ 2 * T ^ 8 := by rw [hT', hD]; ring
  have h_step_hyp_10942 : T ^ (4 * (4 * c₁ + 16)) = (D ^ 4 * T ^ 12) ^ 4 := by rw [hD]; ring
  have ha : (T ^ c₁)⁻¹ = T / D := by rw [hD]; field_simp
  have h_eq_hyp_7790 : 1 ≤ T ^ 8 := one_le_pow₀ val_fld_5822
  have h_step_hyp_49958 : 1 ≤ T' := by rw [h_eq_hyp_3430]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) h_eq_hyp_7790
  have h_step_hyp_24714 : 0 < T' := by linarith
  have h_le_hyp_7958 : e' ≤ (T' ^ 3)⁻¹ := by
    rw [matrix_linear_eq_zero_lem_1192]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h_step_hyp_49958 (by omega))
  have he'0 : 0 ≤ e' := by rw [matrix_linear_eq_zero_lem_1192]; positivity
  have hs : Real.sqrt T' ≤ T' := by
    rw [Real.sqrt_le_iff]; exact ⟨h_step_hyp_24714.le, by nlinarith⟩
  have hr : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
  set X := D ^ 4 * T ^ 12 with hX
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ val_fld_5822)
  have h_step_hyp_61424 : 0 < X := by linarith
  have hpX : p ≤ (X ^ 4)⁻¹ := by rw [← h_step_hyp_10942]; exact hp
  have h_coprime_hyp_30 : p ≤ 1 / 2 := by
    refine hpX.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans hT (le_trans (le_self_pow₀ val_fld_5822
      (by omega : (12 : ℕ) ≠ 0)) (le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hD1))
      (le_self_pow₀ hX1 (by omega : (4 : ℕ) ≠ 0))))))
  have h_step_hyp_27254 := sqrt_le_lem_172 hp0 h_coprime_hyp_30
  have mvpoly_poly_submodule_exists_lem_6 : Real.sqrt p ≤ (X ^ 2)⁻¹ := by
    calc Real.sqrt p ≤ Real.sqrt ((X ^ 4)⁻¹) := Real.sqrt_le_sqrt hpX
      _ = (X ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show X ^ 4 = (X ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hh : Real.sqrt (Real.binEntropy p) ≤ 2 * X⁻¹ := by
    have h4 : Real.binEntropy p ≤ 4 * (X ^ 2)⁻¹ := h_step_hyp_27254.trans (by linarith)
    calc Real.sqrt (Real.binEntropy p) ≤ Real.sqrt (4 * (X ^ 2)⁻¹) := Real.sqrt_le_sqrt h4
      _ = 2 * X⁻¹ := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_inv, Real.sqrt_sq h_step_hyp_61424.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have infPlaceFinPlaceDiscrDef : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have hs0 : 0 ≤ Real.sqrt T' := Real.sqrt_nonneg _
  have hr0 : 0 ≤ Real.sqrt (2 * T) := Real.sqrt_nonneg _
  have h_abs_le_hyp_42 : 2 ≤ T ^ 7 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ val_fld_5822 (by omega)))
  have val_fld_5644 : 16 ≤ T ^ 3 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ val_fld_5822 (by omega)))
  have val_fld_6406 : 10000 ≤ T ^ 2 := by nlinarith
  have h_le_hyp_4852 : 2000 ≤ T ^ 15 := le_trans (by linarith) (le_trans val_fld_6406 (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
  have h_le_hyp_5538 : 200 ≤ T ^ 22 := le_trans (by linarith) (le_trans val_fld_6406 (pow_le_pow_right₀ val_fld_5822 (by norm_num)))
  have val_fld_3162 : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
  have val_fld_802 : D ≤ D ^ 5 := le_self_pow₀ hD1 (by norm_num)
  have h_step_hyp_27566 : 1 ≤ D * T := one_le_mul_of_one_le_of_one_le hD1 val_fld_5822
  have artinGaloisDef_970 : 2 * (D * T) * (1 / T') ≤ 1 / D := by
    have e1 : 2 * (D * T) * (1 / T') = 2 / (D * T ^ 7) := by rw [h_eq_hyp_3430]; field_simp; try ring
    rw [e1, div_le_div_iff₀ (by positivity) hD0]
    have := mul_le_mul_of_nonneg_left h_abs_le_hyp_42 hD0.le
    linarith
  have matrix_linear_le_lem_412 : 2 * (D * T) * (1000 * e' * T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (1000 * e' * T') ≤ 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (1000 * (T' ^ 3)⁻¹ * T') = 2000 / (D ^ 3 * T ^ 15) := by
      rw [h_eq_hyp_3430]; field_simp; try ring
    have h2 : 2000 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul val_fld_3162 h_le_hyp_4852 (by norm_num) (by positivity)
      linarith
    linarith
  have core_arithmetic_mem_lem_348 : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 1 / D := by
    have m1 : 2 * (D * T) * (50 * e' * Real.sqrt T') ≤ 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') := by gcongr
    have e1 : 2 * (D * T) * (50 * (T' ^ 3)⁻¹ * T') = 100 / (D ^ 3 * T ^ 15) := by
      rw [h_eq_hyp_3430]; field_simp; try ring
    have h2 : 100 / (D ^ 3 * T ^ 15) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul val_fld_3162 h_le_hyp_4852 (by norm_num) (by positivity)
      linarith
    linarith
  have finrank_submodule_exists_of_card_zmod_lem : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤ 1 / D := by
    have m1 : 2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) ≤
        2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) := by gcongr
    have e1 : 2 * (D * T) * (2 * (2 * T') * (2 * X⁻¹)) = 16 / (D * T ^ 3) := by
      rw [h_eq_hyp_3430, hX]; field_simp; try ring
    have h2 : 16 / (D * T ^ 3) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul_of_nonneg_left val_fld_5644 hD0.le
      linarith
    linarith
  have artinGaloisDef_74 : 2 * T / (2 * (D * T)) = 1 / D := by field_simp
  have tendstoDef_4 : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 1 / D := by
    have h1 : 1 + D * T ≤ 2 * (D * T) := by linarith
    have m1 : 50 * e' * (1 + D * T) * Real.sqrt (2 * T) ≤ 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) := by
      gcongr
    have e1 : 50 * (T' ^ 3)⁻¹ * (2 * (D * T)) * (2 * T) = 200 / (D ^ 5 * T ^ 22) := by
      rw [h_eq_hyp_3430]; field_simp; try ring
    have h2 : 200 / (D ^ 5 * T ^ 22) ≤ 1 / D := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      have := mul_le_mul val_fld_802 h_le_hyp_5538 (by norm_num) (by positivity)
      linarith
    linarith
  rw [hΛ, ha]
  have hsum : 6 / D ≤ T / D := div_le_div_of_nonneg_right (by linarith) hD0.le
  have expand : 2 * (D * T) * (1 / T' + 1000 * e' * T' + 50 * e' * Real.sqrt T' +
      2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) =
      2 * (D * T) * (1 / T') + 2 * (D * T) * (1000 * e' * T') + 2 * (D * T) * (50 * e' * Real.sqrt T') +
      2 * (D * T) * (2 * (2 * Real.sqrt T') * Real.sqrt (Real.binEntropy p)) := by ring
  have complex_analytic_ne_zero_lem_6 : 1 / D + 1 / D + 1 / D + 1 / D + 1 / D + 1 / D = 6 / D := by ring
  rw [expand]
  linarith [artinGaloisDef_970, matrix_linear_le_lem_412, core_arithmetic_mem_lem_348, finrank_submodule_exists_of_card_zmod_lem, artinGaloisDef_74, tendstoDef_4]

theorem sqrt_le_lem_108 {T e x : ℝ} {c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e)
    (he : e ≤ (T ^ (4 * (c₁ + 5)))⁻¹) (hx0 : 0 ≤ x) (hx : x ≤ (T ^ (4 * (c₁ + 5)))⁻¹) :
    (T ^ (c₁ + 1))⁻¹ + Real.sqrt T * (20 * e + 20 * coreArithmeticDef_620 x T) ≤ (T ^ c₁)⁻¹ := by
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_5822 : 1 ≤ T := by linarith
  set a := T ^ c₁ with ha
  have polynomial_rings_lt_lem_106 : 1 ≤ a := one_le_pow₀ val_fld_5822
  have ha0 : 0 < a := by linarith
  set Y := a * T ^ 5 with hY
  have val_fld_5458 : 1 ≤ T ^ 5 := one_le_pow₀ val_fld_5822
  have h_le_hyp_11368 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le polynomial_rings_lt_lem_106 val_fld_5458
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have h_eq_hyp_4784 : T ≤ Y := le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) (le_mul_of_one_le_left (by positivity) polynomial_rings_lt_lem_106)
  have hTK : T ^ (4 * (c₁ + 5)) = Y ^ 4 := by rw [hY, ha]; ring
  rw [hTK] at he hx
  have h_val_hyp_214 : 2 ≤ Y ^ 4 := le_trans (by norm_num) (le_trans hT (le_trans h_eq_hyp_4784 (le_self_pow₀ h_le_hyp_11368 (by norm_num))))
  have hx12 : x ≤ 1 / 2 := hx.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_val_hyp_214)
  have h_step_hyp_27254 := sqrt_le_lem_172 hx0 hx12
  have hsx : Real.sqrt x ≤ (Y ^ 2)⁻¹ := by
    calc Real.sqrt x ≤ Real.sqrt ((Y ^ 4)⁻¹) := Real.sqrt_le_sqrt hx
      _ = (Y ^ 2)⁻¹ := by
        rw [Real.sqrt_inv, show Y ^ 4 = (Y ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have h_step_hyp_16180 : x * T ≤ (Y ^ 2)⁻¹ := by
    have h1 : x * T ≤ (Y ^ 4)⁻¹ * Y := mul_le_mul hx h_eq_hyp_4784 val_fld_2864.le (by positivity)
    have h2 : (Y ^ 4)⁻¹ * Y ≤ (Y ^ 2)⁻¹ := by
      rw [show (Y ^ 4)⁻¹ * Y = ((Y ^ 2)⁻¹) * (Y / Y ^ 2) by field_simp; try ring]
      have : Y / Y ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      have h0 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      nlinarith
    linarith
  have hf : coreArithmeticDef_620 x T ≤ 3 * Y⁻¹ := by
    unfold coreArithmeticDef_620
    have h5 : Real.binEntropy x + x * T ≤ (3 * Y⁻¹) ^ 2 := by
      have : (3 * Y⁻¹) ^ 2 = 9 * (Y ^ 2)⁻¹ := by field_simp; try ring
      have h_mem_hyp_2592 : 0 ≤ (Y ^ 2)⁻¹ := by positivity
      rw [this]; linarith
    calc Real.sqrt (Real.binEntropy x + x * T) ≤ Real.sqrt ((3 * Y⁻¹) ^ 2) := Real.sqrt_le_sqrt h5
      _ = 3 * Y⁻¹ := Real.sqrt_sq (by positivity)
  have h_ideal_eq_hyp_48 : e ≤ Y⁻¹ := he.trans (inv_anti₀ h_mem_hyp_2608 (le_self_pow₀ h_le_hyp_11368 (by norm_num)))
  have h_sum_hyp_338 : Real.sqrt T ≤ T := by rw [Real.sqrt_le_iff]; exact ⟨val_fld_2864.le, by nlinarith⟩
  have core_arithmetic_prop_lem_2620 : 20 * e + 20 * coreArithmeticDef_620 x T ≤ 80 * Y⁻¹ := by linarith
  have h_eq_zero_hyp_18 : 0 ≤ 20 * e + 20 * coreArithmeticDef_620 x T := by
    have : 0 ≤ coreArithmeticDef_620 x T := Real.sqrt_nonneg _
    linarith
  have m1 : Real.sqrt T * (20 * e + 20 * coreArithmeticDef_620 x T) ≤ T * (80 * Y⁻¹) :=
    mul_le_mul h_sum_hyp_338 core_arithmetic_prop_lem_2620 h_eq_zero_hyp_18 val_fld_2864.le
  have e1 : T * (80 * Y⁻¹) = 80 / (a * T ^ 4) := by rw [hY]; field_simp; try ring
  have e2 : (T ^ (c₁ + 1))⁻¹ = 1 / (a * T) := by rw [ha, pow_succ]; field_simp
  have matrix_linear_eq_lem_9940 : (T ^ c₁)⁻¹ = 1 / a := by rw [ha, one_div]
  rw [e2, matrix_linear_eq_lem_9940]
  have val_fld_1524 : 100 * T ≤ T ^ 4 := by
    have : T ≤ T ^ 3 := le_self_pow₀ val_fld_5822 (by norm_num)
    nlinarith
  have linear_recurrence_eq_lem_486 : 80 / (a * T ^ 4) ≤ 1 / (a * T) * (4 / 5) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have linear_recurrence_eq_lem_500 : 1 / (a * T) ≤ 1 / a * (1 / 100) := by
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  have linear_recurrence_eq_lem_320 : 0 ≤ 1 / a := by positivity
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs50.CoreArithmeticNs3190
