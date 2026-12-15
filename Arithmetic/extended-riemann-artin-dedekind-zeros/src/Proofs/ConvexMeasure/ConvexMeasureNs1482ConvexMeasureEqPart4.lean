module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482AbsLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem convex_measure_eq_lem_1736 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n (c • a) b = c * sumIntegralDef n a b := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem convex_measure_eq_lem_7202 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    sumIntegralDef n a (c • b) = c * sumIntegralDef n a b := by
  unfold sumIntegralDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem convex_measure_prop_of_log_lem_18 (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc)
    (h_step_hyp_578 : w.ConvexMeasureNs1206 sc Q a) (h_step_hyp_28936 : w.ConvexMeasureNs1206 sc Q (c • a))
    (h_step_hyp_1282 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {h_step_hyp_55514 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (h_step_hyp_7920 : AbsZmodStruct2 h_step_hyp_55514) {h_step_hyp_52278 : ZmodLogZmodStruct w sc q a} {h_step_hyp_28448 : ZmodLogZmodStruct w sc q (c • a)}
    (ha : AbsZmodStruct2 h_step_hyp_52278) (hca : AbsZmodStruct2 h_step_hyp_28448) : MatrixLinearExpansionNs (ConvexMeasureNs1988.smul c h_step_hyp_52278.toConvexMeasureNs1988) h_step_hyp_28448.toConvexMeasureNs1988 ((1 + c) * tendstoDef sc 2) := by
  intro X hX
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, h_step_hyp_27284⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := h_step_hyp_27284 ▸ Real.rpow_pos_of_pos val_fld_2864 _
  have hu1 : u ≤ 1 := h_step_hyp_27284 ▸ Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [h_step_hyp_27284, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
  have h_le_hyp_11710 : 1 / sc.T = u ^ 9 := by
    rw [deriv_coeff_nat_deg_le_lem_6]
    norm_num [Real.rpow_neg_one]
  have he1 : tendstoDef sc 1 = u ^ 3 := by
    rw [deriv_coeff_nat_deg_le_lem_6, tendstoDef]
    norm_num
  have matrix_linear_eq_lem_6442 : tendstoDef sc 2 = u := by
    rw [h_step_hyp_27284, tendstoDef]
    norm_num
  have h_le_hyp_5454 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_le_hyp_3892 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.finrank_abs_zmod_eq_lem X hX)
  have hnca := abs_le.mp (hca.finrank_abs_zmod_eq_lem X hX)
  have hip := abs_le.mp (abs_le_of_log_zmod_lem hQ h_step_hyp_55370 hT h_step_hyp_578 h_step_hyp_28936 h_step_hyp_1282 h_step_hyp_7920 ha hca hX)
  rw [convex_measure_eq_lem_1736, convex_measure_eq_lem_7202] at hnca
  rw [convex_measure_eq_lem_7202] at hip
  rw [h_le_hyp_11710] at hna hnca
  rw [matrix_linear_eq_lem_6442] at hip
  set g := sumIntegralDef sc.n a a
  set A := norm_integral_eq_of_measurable_lem (h_step_hyp_52278.Y X)
  set B := norm_integral_eq_of_measurable_lem (h_step_hyp_28448.Y X)
  set P := tensorLiouvilleDef_126 (h_step_hyp_52278.Y X) (h_step_hyp_28448.Y X)
  have hd : dist ((ConvexMeasureNs1988.smul c h_step_hyp_52278.toConvexMeasureNs1988).Y X) (h_step_hyp_28448.toConvexMeasureNs1988.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • h_step_hyp_52278.Y X) (h_step_hyp_28448.Y X) ^ 2 = _
    rw [abs_le_lem_16, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((ConvexMeasureNs1988.smul c h_step_hyp_52278.toConvexMeasureNs1988).Y X) (h_step_hyp_28448.toConvexMeasureNs1988.Y X) ^ 2 ≤ ((1 + c) * tendstoDef sc 2) ^ 2 := by
    rw [hd, matrix_linear_eq_lem_6442]
    have linear_recurrence_eq_lem_486 : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left h_le_hyp_5454 (by positivity)
    have linear_recurrence_eq_lem_500 : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * tendstoDef sc 2 := by rw [matrix_linear_eq_lem_6442]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end ArtinDedekindLSeries.ConvexMeasureNs1482
