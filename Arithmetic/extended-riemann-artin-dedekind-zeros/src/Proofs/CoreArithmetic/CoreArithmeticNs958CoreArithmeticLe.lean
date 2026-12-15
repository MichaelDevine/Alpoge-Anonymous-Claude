module
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs958

open AnalyticZeroFree ArtinDedekindLSeries.ConvexMeasureNs1482

theorem core_arithmetic_le_lem_2102 (sc : CoreArithmeticNs3364) (mvpoly_poly_supp_mem_lem_114 : IsTendstoEqPred20 sc) (ϖ : ℝ) (hϖ : sc.T ≤ ϖ) :
    3 * (4 * tendstoDef sc 5 + 20 * tendstoDef sc 5 + 100 / ϖ) ≤ tendstoDef sc 6 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := mvpoly_poly_supp_mem_lem_114.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  set u : ℝ := sc.T ^ (1 / 729 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 729) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
    congr 1
    ring
  have h_le_hyp_5278 : tendstoDef sc 5 = (u ^ 3)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have h_exp_le_hyp_48 : tendstoDef sc 6 = (u ^ 1)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold tendstoDef
    norm_num
  have h_step_hyp_98 : sc.T = u ^ 729 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have h_le_hyp_12772 : (20 : ℝ) ≤ u := by
    by_contra hlt
    push_neg at hlt
    have h1 : u ^ 729 < 20 ^ 729 := pow_lt_pow_left₀ hlt hu0.le (by norm_num)
    have h2 : (20 : ℝ) ^ 729 ≤ (10 ^ 2) ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) 729
    have h3 : ((10 : ℝ) ^ 2) ^ 729 < 10 ^ 5000 := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by norm_num) (by norm_num)
    have h_step_hyp_26376 : sc.T < sc.T :=
      calc sc.T = u ^ 729 := h_step_hyp_98
        _ < 20 ^ 729 := h1
        _ ≤ (10 ^ 2) ^ 729 := h2
        _ < 10 ^ 5000 := h3
        _ ≤ sc.T := val_fld_2864
    exact lt_irrefl _ h_step_hyp_26376
  have hu3 : u ^ 3 ≤ ϖ := by
    refine le_trans ?_ hϖ
    rw [h_step_hyp_98]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_lt_hyp_122 : 0 < u ^ 3 := by positivity
  have h_le_hyp_11280 : 100 / ϖ ≤ 100 * (u ^ 3)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h_lt_hyp_122 hu3) (by norm_num)
  have hu2 : (400 : ℝ) ≤ u ^ 2 := by nlinarith
  have h_le_hyp_9106 : (u ^ 2)⁻¹ ≤ (400 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hu2
  have hx : 372 * (u ^ 3)⁻¹ ≤ (u ^ 1)⁻¹ := by
    have e1 : 372 * (u ^ 3)⁻¹ = (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ := by
      rw [show u ^ 3 = u ^ 2 * u ^ 1 by ring, mul_inv]
      ring
    rw [e1]
    have h_step_hyp_1948 : 372 * (u ^ 2)⁻¹ ≤ 1 := by
      have : (372 : ℝ) * (400 : ℝ)⁻¹ ≤ 1 := by norm_num
      nlinarith
    calc (372 * (u ^ 2)⁻¹) * (u ^ 1)⁻¹ ≤ 1 * (u ^ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right h_step_hyp_1948 (by positivity)
      _ = (u ^ 1)⁻¹ := one_mul _
  rw [h_le_hyp_5278, h_exp_le_hyp_48]
  linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs958
