module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.MatrixLinear.AnalyticZeroFreeArtinGaloisMatrix
public import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
public import Proofs.CoreArithmetic.AnalyticZeroFreeLineCoreArithmeticEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeMatrixMatrix212
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.LiftDataInj48Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart49

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs2808

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem matrix_linear_eq_lem_2092 {A : MatrixLinearNs110} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

theorem convex_measure_le_lem_2022 {A : MatrixLinearNs110} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [matrix_linear_eq_lem_2092 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (t • u) (t • x)]

theorem core_arithmetic_le_lem_6688 {A : MatrixLinearNs110} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 := convex_measure_le_lem_2022 ht hu hud
  have h3 := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))]

theorem convex_measure_le_lem_4002 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {x u : w.A.M.F} (hx0 : x.integrable_integral_eq_of_tendsto_lem = 0) {t : ℝ≥0} (ht : 0 < t)
    {R : ℕ} {o e G D : ℝ} (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) (ha : w.ConvexMeasureNs14 x G D e) :
    ∃ IsMvpolyPolyLtPred22 : w.A.M.F, w.A.ConvexMeasureReductionNs2 IsMvpolyPolyLtPred22 ∧ ConvexMeasureNs2026.ConvexMeasureNs836 IsMvpolyPolyLtPred22 (2 * R + 2) ∧ w.d.D IsMvpolyPolyLtPred22 ≤ t * D ∧
      dist IsMvpolyPolyLtPred22 (t • x) ≤ 2 + 2 * (t * e) + 4 * (t * o) := by
  have hm : mass_2 (w.A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 w.A
  obtain ⟨a, h_mem_hyp_1580, hae⟩ := ha
  have core_arithmetic_prop_lem_2528 := IsRat.smul w.witt_subspace_eq_of_mvpoly_poly_lem_350 h_mem_hyp_1580 t
  have hc := IsRat.convex_measure_le_lem_8 w.witt_subspace_eq_of_mvpoly_poly_lem_350 core_arithmetic_prop_lem_2528 (R : ℝ≥0)
  set y := (t • a).convex_measure_le_lem_8 (R : ℝ≥0) with hy
  have h_abs_le_hyp_102 : |y.integrable_integral_eq_of_tendsto_lem| ≤ R := by
    have h1 := FilteredRingGrading.abs_le_lem_1098 hm y
    have h2 := FilteredRingGrading.ConvexMeasureNs78.abs_le_lem_2132 (FilteredRingGrading.convex_measure_prop_lem_1338 (t • a) (R : ℝ≥0)) (by positivity) hm.le
    simp only [NNReal.coe_natCast] at h2
    linarith
  have hc' : IsRat w.d y.matrix_linear_eq_lem_3254 (2 * R) (t * D) := hc.mono (by simp only [NNReal.coe_natCast]; linarith)
    (by simp)
  obtain ⟨IsMvpolyPolyLtPred22, h_eq_hyp_7792, h_step_hyp_28526, h_mem_hyp_2902, h_step_hyp_314, -⟩ :=
    IsRat.convex_measure_prop_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hc' (δ := 1) (R' := ((2 * R + 2 : ℕ) : ℝ)) one_pos (by push_cast; linarith)
  have hint : ConvexMeasureNs2026.ConvexMeasureNs836 IsMvpolyPolyLtPred22 (2 * R + 2) := by
    obtain ⟨hs, hr⟩ := h_step_hyp_28526
    refine ⟨fun a => by simpa using hs a, hr.1, ?_⟩
    simpa using hr.2 (((2 * R + 2 : ℕ) : ℝ) + 1) (by linarith)
  refine ⟨IsMvpolyPolyLtPred22, h_eq_hyp_7792, hint, h_mem_hyp_2902, ?_⟩
  have hyx : dist y (t • x) ≤ t * e + 2 * (t * o) := by
    have h1 : dist y ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) ≤ dist (t • a) (t • x) :=
      by simpa using (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • a) (t • x)
    have h2 : dist (t • a) (t • x) ≤ t * e := by
      rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem]
      exact mul_le_mul_of_nonneg_left hae t.2
    have h3 := convex_measure_le_lem_2022 ht hu hud
    linarith [dist_triangle y ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • x)]
  have h_eq_zero_hyp_126 : (t • x).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, hx0, mul_zero]
  have hyc : dist y y.matrix_linear_eq_lem_3254 ≤ |y.integrable_integral_eq_of_tendsto_lem| := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_2794 hm y y.matrix_linear_eq_lem_3254
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_670 hm, FilteredRingGrading.convex_measure_eq_zero_lem_532 hm, dist_self, sub_zero] at h1
    have h2 : dist y y.matrix_linear_eq_lem_3254 ^ 2 ≤ |y.integrable_integral_eq_of_tendsto_lem| ^ 2 := by rw [h1, sq_abs]; linarith
    exact (pow_le_pow_iff_left₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 h2
  have h_step_hyp_56996 : |y.integrable_integral_eq_of_tendsto_lem| ≤ dist y (t • x) := by
    have := FilteredRingGrading.abs_le_lem_2170 hm y (t • x)
    rwa [h_eq_zero_hyp_126, sub_zero] at this
  have := dist_triangle IsMvpolyPolyLtPred22 y.matrix_linear_eq_lem_3254 (t • x)
  have := dist_triangle y.matrix_linear_eq_lem_3254 y (t • x)
  linarith [dist_comm y y.matrix_linear_eq_lem_3254]

end ArtinDedekindLSeries.MatrixLinearNs2808
