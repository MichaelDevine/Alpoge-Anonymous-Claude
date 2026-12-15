module
public import Proofs.ConvexMeasure.ConvexMeasureNs440Zmod364
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

private theorem convex_measure_eq_lem_3644 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {u : w.A.M.F} {R : ℕ} (hu : ConvexMeasureExactNs u (R : ℝ)) :
    u.convex_measure_le_lem_8 (R : ℝ≥0) = u := by
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    exact c1
  · rfl
  · symm
    apply h2
    push_cast at c2
    linarith

private theorem convex_measure_le_lem_232 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {u x : w.A.M.F} {R : ℕ} (hu : ConvexMeasureNs2026.ConvexMeasureNs836 u R) {e : ℝ}
    (h_step_hyp_61118 : dist u x ≤ e) : dist u (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) ≤ e + 1 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  have coreArithmeticDef_1016 : dist (x.convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos (x.convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist u (x.convex_measure_le_lem_8 (R : ℝ≥0)) ≤ e := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul u x
    rw [convex_measure_eq_lem_3644 (AnalyticZeroFree.matrix_linear_le_lem_470 hu)] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans h_step_hyp_61118
  linarith [dist_triangle u (x.convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R x)]

theorem core_arithmetic_eq_of_zmod_lem_208 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {x : w.A.M.F} {ρ B o : ℝ} (h : w.ConvexMeasureNs14 x ρ B o) {t : ℝ≥0} (ht : 1 ≤ t)
    {R : ℕ} (hR : t * (ρ + o) + 4 ≤ R) :
    ∃ z : w.A.M.F, ConvexMeasureNs2026.ConvexMeasureNs836 z R ∧ w.A.ConvexMeasureReductionNs2 z ∧ w.d.D z ≤ t * B ∧ dist z (t • x) ≤ t * o + 4 ∧
      dist z (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 3 * (t * o) + 10 := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  obtain ⟨y, hy, hyx⟩ := h
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by linarith
  have ho : 0 ≤ o := dist_nonneg.trans hyx
  have hto : (0 : ℝ) ≤ t * o := mul_nonneg matrix_linear_exists_lem_1318.le ho
  have h_step_hyp_62336 : (t : ℝ) * ρ + 2 * 1 ≤ R := by
    have := mul_add (t : ℝ) ρ o
    linarith
  obtain ⟨u, hfin, h_log_eq_hyp_4, hD, hdist, -⟩ := IsRat.convex_measure_prop_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 (hy.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 t) (δ := 1)
    (R' := (R : ℝ)) one_pos h_step_hyp_62336
  have hz : ConvexMeasureNs2026.ConvexMeasureNs836 u R := by
    obtain ⟨hs, hr⟩ := h_log_eq_hyp_4
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 ((R : ℝ) + 1) (by linarith)
  have h_step_hyp_47996 : dist u (t • x) ≤ t * o + 2 := by
    have h1 : dist (t • y) (t • x) ≤ t * o := by
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left hyx t.2
    linarith [dist_triangle u (t • y) (t • x)]
  have hint := convex_measure_le_lem_232 hz h_step_hyp_47996
  exact ⟨u, hz, hfin, hD, by linarith, by linarith⟩

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs2110
