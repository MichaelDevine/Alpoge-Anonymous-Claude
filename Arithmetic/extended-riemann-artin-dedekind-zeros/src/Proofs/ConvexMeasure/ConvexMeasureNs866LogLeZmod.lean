module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem log_le_of_zmod_lem_16 (hT : IsTendstoEqPred20 sc) (J : w.ConvexMeasureNs1206 sc Q a) :
    sumIntegralDef sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [sc.combinatorics_graph_le_lem_1878]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.combinatorics_graph_le_lem_1604⟩
  exact (log_le_of_measurable_lem_4 J.convex_measure_eq_lem_2594.1 J.le_one h_le_hyp_11368 hs).trans hT.2.1

theorem convex_measure_le_lem_2210 (hT : IsTendstoEqPred20 sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.artin_galois_le_lem_1846]) (by norm_num)

theorem convex_measure_le_lem_2484 (hT : IsTendstoEqPred20 sc) : 100 * sc.e * sc.T ≤ 1 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg val_fld_2864.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he val_fld_2864.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one val_fld_2864]
    exact sc.artin_galois_le_lem_1846
  nlinarith [h_ideal_eq_hyp_18, hinv]

theorem convex_measure_le_of_zmod_lem_172 (hT : IsTendstoEqPred20 sc) (J : w.ConvexMeasureNs1206 sc Q a) {X : towerBound → ZMod Q} (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w J hX)).2
  have hg := log_le_of_zmod_lem_16 hT J
  have h1 := convex_measure_le_lem_2210 hT
  have h_le_hyp_11280 := convex_measure_le_lem_2484 hT
  linarith

theorem convex_measure_le_of_zmod_lem_156 (hT : IsTendstoEqPred20 sc) (J : w.ConvexMeasureNs1206 sc Q a) {ζ : ZmodLogZmodStruct w sc q a} (hζ : AbsZmodStruct2 ζ)
    {X : towerBound → ZMod q} (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.finrank_abs_zmod_eq_lem X hX)).2
  have hg := log_le_of_zmod_lem_16 hT J
  have h1 := convex_measure_le_lem_2210 hT
  have val_fld_5822 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]
    linarith [sc.artin_galois_le_lem_1846]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs866
