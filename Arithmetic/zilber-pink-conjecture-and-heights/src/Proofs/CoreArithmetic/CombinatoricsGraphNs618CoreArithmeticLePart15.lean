module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyArtinGalois72

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs1038
open AnalyticZeroFree

theorem core_arithmetic_le_lem_1436 {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    artinGaloisDef_72 τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have h_lt_hyp_1728 : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_hyp_8702 hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos h_lt_hyp_1728 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos h_lt_hyp_1728 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos h_lt_hyp_1728 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos h_lt_hyp_1728 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos h_lt_hyp_1728 375).le
    positivity
  unfold artinGaloisDef_72
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem log_le_lem_1452 {val_fld_3224 T β P u : ℝ} (h_le_hyp_8404 : 100 ≤ val_fld_3224) (hT : T = val_fld_3224 ^ 30) (hβ : 1 ≤ β)
    (h_log_le_hyp_372 : Real.log β ≤ T) (hP : 1 ≤ P) (h_step_hyp_50318 : P ≤ val_fld_3224) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have h_lt_hyp_572 : 0 < val_fld_3224 := by linarith
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_le_hyp_9146 : val_fld_3224 ≤ T := by rw [hT]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have val_fld_2864 : 0 < T := by linarith
  have val_fld_6406 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ val_fld_3224 * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le val_fld_5822 hβ) val_fld_6406
  have hu' : u ≤ 8 * (val_fld_3224 * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * val_fld_3224 * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1696.le) (sq_nonneg T)
      _ = 8 * (val_fld_3224 * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * val_fld_3224 * β * T ^ 2 := by linarith
  have diff_on_diff_exists_lem_8 : Real.log (1 + u) ≤ Real.log (16 * val_fld_3224 * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * val_fld_3224 * β * T ^ 2) = Real.log (16 * val_fld_3224) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) h_lt_hyp_572) h_ne_zero_hyp_1696).ne' (pow_pos val_fld_2864 2).ne',
      Real.log_mul (mul_pos (by norm_num) h_lt_hyp_572).ne' h_ne_zero_hyp_1696.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * val_fld_3224) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * val_fld_3224 by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos val_fld_2864
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem log_le_lem_1598 {val_fld_3224 T β : ℝ} (h_le_hyp_8404 : 100 ≤ val_fld_3224) (hT : T = val_fld_3224 ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * val_fld_3224 ^ 61) := by
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have val_fld_6406 : T ^ 2 = val_fld_3224 ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * val_fld_3224 ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ val_fld_5822)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [val_fld_6406]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ val_fld_3224 by linarith) (le_trans zero_le_one hY)
  rw [val_fld_6406]
  linarith

theorem core_arithmetic_le_lem_3886 {val_fld_3224 T β τ d P u Γ q q' : ℝ} {c : ℕ} (h_le_hyp_8404 : 100 ≤ val_fld_3224) (hT : T = val_fld_3224 ^ 30) (hc : 1000 ≤ c)
    (h_step_hyp_55652 : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (core_arithmetic_exists_lem_828 : 0 ≤ d) (hd : d ≤ val_fld_3224) (hP : 1 ≤ P) (h_step_hyp_50318 : P ≤ val_fld_3224) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * val_fld_3224) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (val_fld_3224 ^ 1000)⁻¹ := by
  have val_fld_5822 : (1 : ℝ) ≤ val_fld_3224 := by linarith
  have h_lt_hyp_572 : 0 < val_fld_3224 := by linarith
  have h_step_hyp_26376 : val_fld_3224 ≤ T := by rw [hT]; exact le_self_pow₀ val_fld_5822 (by norm_num)
  have h_le_hyp_14072 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have h_le_hyp_10210 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ h_le_hyp_14072 hc) h_step_hyp_55652
  have h_le_hyp_2972 : 1 ≤ β := le_trans (one_le_pow₀ h_le_hyp_14072) h_le_hyp_10210
  have h_ne_zero_hyp_1696 : 0 < β := by linarith
  have h_le_hyp_12266 : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos h_ne_zero_hyp_1696 h_lt_hyp_572) 3) hΓ
  have hu' : u ≤ 8 * val_fld_3224 * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_1696.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ h_le_hyp_12266 (pow_pos h_ne_zero_hyp_1696 2)]
    calc d * u * β ^ 2 ≤ val_fld_3224 * (8 * val_fld_3224 * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 h_lt_hyp_572.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * val_fld_3224 ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * val_fld_3224 ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (pow_pos h_ne_zero_hyp_1696 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * val_fld_3224) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have polynomial_rings_eq_lem_1442 : 0 < q' * Γ := mul_pos h h_le_hyp_12266
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 hu0) hq') polynomial_rings_eq_lem_1442 hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ h_le_hyp_14072 (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := h_le_hyp_10210
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos h_ne_zero_hyp_1696 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 h_ne_zero_hyp_1696.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have h_dvd_hyp_98 : 8 * T ^ 2 * val_fld_3224 ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = val_fld_3224 ^ 1000 * val_fld_3224 ^ 20 := by rw [hT]; ring
    have b : 8 ≤ val_fld_3224 ^ 20 := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ h_le_hyp_14072 (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos h_lt_hyp_572 1000).le
    have h_step_hyp_39832 : 8 * val_fld_3224 ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * val_fld_3224 ^ 1000 = T ^ 2 * (8 * val_fld_3224 ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left h_step_hyp_39832 (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (val_fld_3224 ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos h_ne_zero_hyp_1696 2) (pow_pos h_lt_hyp_572 1000)]
    have := le_self_pow₀ h_le_hyp_2972 (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.CoreArithmeticNs1038
