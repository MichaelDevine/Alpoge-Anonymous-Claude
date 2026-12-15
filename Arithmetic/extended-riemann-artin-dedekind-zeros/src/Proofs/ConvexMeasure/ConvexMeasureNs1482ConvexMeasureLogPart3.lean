module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs1482AbsLeLog
public import Proofs.ConvexMeasure.ConvexMeasureNs422CombinatoricsGraphLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem convex_measure_prop_of_log_lem_82 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : IsTendstoEqPred20 sc) (h_step_hyp_578 : w.ConvexMeasureNs1206 sc Q a)
    (h_step_hyp_60576 : w.ConvexMeasureNs1206 sc Q b) (h_step_hyp_10688 : w.ConvexMeasureNs1206 sc Q (a + b))
    (h_step_hyp_58408 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_step_hyp_31718 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (h_step_hyp_43200 : AbsZmodStruct2 h_step_hyp_31718)
    (h_step_hyp_1896 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {h_step_hyp_46562 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (h_step_hyp_6676 : AbsZmodStruct2 h_step_hyp_46562)
    (h_step_hyp_37788 : w.ConvexMeasureNs1206 sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {h_step_hyp_15858 : ZmodLogZmodStruct w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (h_step_hyp_916 : AbsZmodStruct2 h_step_hyp_15858) {h_step_hyp_52278 : ZmodLogZmodStruct w sc q a} {h_step_hyp_9794 : ZmodLogZmodStruct w sc q b}
    {h_step_hyp_10894 : ZmodLogZmodStruct w sc q (a + b)} (ha : AbsZmodStruct2 h_step_hyp_52278) (hb : AbsZmodStruct2 h_step_hyp_9794) (hab : AbsZmodStruct2 h_step_hyp_10894) :
    MatrixLinearExpansionNs (add h_step_hyp_52278.toConvexMeasureNs1988 h_step_hyp_9794.toConvexMeasureNs1988) h_step_hyp_10894.toConvexMeasureNs1988 (tendstoDef sc 2) := by
  unfold ArtinDedekindLSeries.PolynomialRingsNs52.MatrixLinearExpansionNs
  intro X hX
  show dist (h_step_hyp_52278.Y X ⊞₂ h_step_hyp_9794.Y X) (h_step_hyp_10894.Y X) ≤ tendstoDef sc 2
  have h_le_hyp_1528 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_le_hyp_1528
  have h_eq_hyp_1640 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 h_step_hyp_578.convex_measure_eq_lem_2594.1 h_step_hyp_578.convex_measure_eq_lem_2594.1 h_step_hyp_578.le_one h_step_hyp_578.le_one h_step_hyp_578.supp
  have h_eq_hyp_8566 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 h_step_hyp_578.convex_measure_eq_lem_2594.1 h_step_hyp_60576.convex_measure_eq_lem_2594.1 h_step_hyp_578.le_one h_step_hyp_60576.le_one h_step_hyp_578.supp
  have h_eq_hyp_6590 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 h_step_hyp_60576.convex_measure_eq_lem_2594.1 h_step_hyp_578.convex_measure_eq_lem_2594.1 h_step_hyp_60576.le_one h_step_hyp_578.le_one h_step_hyp_60576.supp
  have h_eq_hyp_4316 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 h_step_hyp_60576.convex_measure_eq_lem_2594.1 h_step_hyp_60576.convex_measure_eq_lem_2594.1 h_step_hyp_60576.le_one h_step_hyp_60576.le_one h_step_hyp_60576.supp
  have h_eq_hyp_3318 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 h_step_hyp_10688.convex_measure_eq_lem_2594.1 h_step_hyp_578.convex_measure_eq_lem_2594.1 h_step_hyp_10688.le_one h_step_hyp_578.le_one h_step_hyp_10688.supp
  have coreArithmeticDef_1980 := ConvexMeasureNs422.integrable_eq_of_measurable_lem_8 h_step_hyp_10688.convex_measure_eq_lem_2594.1 h_step_hyp_60576.convex_measure_eq_lem_2594.1 h_step_hyp_10688.le_one h_step_hyp_60576.le_one h_step_hyp_10688.supp
  have h_step_hyp_32284 : sumIntegralDef sc.n (a + b) a = sumIntegralDef sc.n a a + sumIntegralDef sc.n a b := by
    rw [ConvexMeasureNs422.integrable_eq_lem_108, ConvexMeasureNs422.convex_measure_eq_of_integrable_lem_16 _ _ _ _ h_eq_hyp_1640 h_eq_hyp_8566]
  have h_step_hyp_45612 : sumIntegralDef sc.n (a + b) b = sumIntegralDef sc.n a b + sumIntegralDef sc.n b b := by
    rw [ConvexMeasureNs422.integrable_eq_lem_108, ConvexMeasureNs422.convex_measure_eq_of_integrable_lem_16 _ _ _ _ h_eq_hyp_6590 h_eq_hyp_4316, ConvexMeasureNs422.integrable_eq_lem_108 sc.n b a]
  have core_arithmetic_eq_lem_15124 : sumIntegralDef sc.n (a + b) (a + b) =
      sumIntegralDef sc.n a a + 2 * sumIntegralDef sc.n a b + sumIntegralDef sc.n b b := by
    rw [ConvexMeasureNs422.convex_measure_eq_of_integrable_lem_16 _ _ _ _ h_eq_hyp_3318 coreArithmeticDef_1980, h_step_hyp_32284, h_step_hyp_45612]
    ring
  have h1 := abs_le_of_log_zmod_lem hQ h_step_hyp_55370 hT h_step_hyp_578 h_step_hyp_60576 h_step_hyp_58408 h_step_hyp_43200 ha hb hX
  have h2 := abs_le_of_log_zmod_lem hQ h_step_hyp_55370 hT h_step_hyp_10688 h_step_hyp_578 h_step_hyp_1896 h_step_hyp_6676 hab ha hX
  have h3 := abs_le_of_log_zmod_lem hQ h_step_hyp_55370 hT h_step_hyp_10688 h_step_hyp_60576 h_step_hyp_37788 h_step_hyp_916 hab hb hX
  rw [h_step_hyp_32284] at h2
  rw [h_step_hyp_45612] at h3
  have n1 := ha.finrank_abs_zmod_eq_lem X hX
  have polynomial_rings_not_lem_24 := hb.finrank_abs_zmod_eq_lem X hX
  have convexMeasureDef_106 := hab.finrank_abs_zmod_eq_lem X hX
  rw [core_arithmetic_eq_lem_15124] at convexMeasureDef_106
  have key := ConvexMeasureNs422.combinatorics_graph_le_lem_898 (u := h_step_hyp_52278.Y X) (v := h_step_hyp_9794.Y X) (z := h_step_hyp_10894.Y X) (η := 1 / sc.T)
    (δ := tendstoDef sc 2 ^ 2 / 100) (A := sumIntegralDef sc.n a a) (B := sumIntegralDef sc.n b b) (C := sumIntegralDef sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp polynomial_rings_not_lem_24).2]) (by linarith [(abs_le.mp convexMeasureDef_106).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have val_fld_5458 : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_log_le_hyp_390 : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos h_log_le_hyp_390 _
  have h_le_hyp_11710 : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_log_le_hyp_390.le]
    norm_num [Real.rpow_neg_one]
  have matrix_linear_eq_lem_6442 : tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold tendstoDef
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [h_le_hyp_11710, div_le_iff₀ h_log_le_hyp_390]
    nlinarith
  have hsq : dist (h_step_hyp_52278.Y X ⊞₂ h_step_hyp_9794.Y X) (h_step_hyp_10894.Y X) ^ 2 ≤ tendstoDef sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← h_le_hyp_11710, matrix_linear_eq_lem_6442]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [matrix_linear_eq_lem_6442]; positivity) two_ne_zero).1 hsq

end ArtinDedekindLSeries.ConvexMeasureNs1482
