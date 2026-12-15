module

public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs940

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem sum_le_of_inj_lem_10 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → ConvexMeasureNs1988 w Γ) (X : towerBound → Γ)
    (y : w.A.M.F) (hy : y.integrable_integral_eq_of_tendsto_lem = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) y ≤ tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R z).Y X) y := by
  classical
  set D := PolynomialRingsNs52.injDef_34 hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have h_inj_hyp_48 : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let submoduleDef_176 : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have h_eq_hyp_7932 : ∀ v, D.z v = submoduleDef_176 (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [submoduleDef_176, h, dite_true]
    rw [h_inj_hyp_48 h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have matrixLinearDef_1242 : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 (nd v)) = 0 := by
    intro v
    simp [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, D, PolynomialRingsNs52.injDef_34, AnalyticZeroFree.matrixDetDef_40, PolynomialRingsNs52.matrixDef_26, ConvexMeasureNs2026.IsConvexMeasureExistsPred2, nd]
  let Λ := ConvexMeasureNs2026.ConvexMeasureNs412.mvpoly_poly_eq_lem ℚ
  have hHN := D.convex_measure_lt_lem_356 Λ N submoduleDef_176 nd hN matrixLinearDef_1242 h_eq_hyp_7932
  have h1 := hHN.le (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ y) (by
    unfold ConvexMeasureNs2026.ConvexMeasureNs1422.ConvexMeasureNs310
    rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]
    simp)
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.sum_le_lem_1438] at h1
  have hoff : D.MatrixLinearNs2764 (primeDef pt) := by
    refine AnalyticZeroFree.convex_measure_prop_of_matrix_det_lem_2 _ _ (Int.isCoprime_iff_gcd_eq_one.2 matrix_linear_exists_lem_288.1) (fun v => ?_) _ R _
    have := matrix_linear_exists_lem_288.2 v
    simp only [PolynomialRingsNs52.matrixDef_26]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := ConvexMeasureNs2026.convex_measure_eq_zero_lem_962 hoff.1
  have h2 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ y) (D.matrixLinearDef_38.convexMeasureDef_74 Λ 0) s
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, ConvexMeasureNs2026.CoreArithmeticNs2430.convex_measure_eq_lem_1782, ConvexMeasureNs2026.ConvexMeasureNs412.matrix_linear_lt_lem_8] at h2
  have h3 : D.matrixLinearDef_38.convex_measure_eq_lem_120 (ConvexMeasureNs2026.IsConvexMeasureExistsPred2 s) = D.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt) := by
    rw [AnalyticZeroFree.convex_measure_eq_lem_3272 D (ConvexMeasureNs2026.convex_measure_ne_zero_lem_80 s) hoff (by rw [hs]; simp; ring), ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 D hoff]
  have hsum : ∑ u ∈ N, tensorLiouvilleDef_126 (submoduleDef_176 u) y = ∑ v, tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => h_inj_hyp_48 h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← h_eq_hyp_7932]
    rfl
  have hyc : y.matrix_linear_eq_lem_3254 = y := by
    unfold FilteredRingGrading.matrix_linear_eq_lem_3254
    rw [hy, neg_zero, FilteredRingGrading.convex_measure_eq_lem_2798]
  have h_mem_hyp_3636 : tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt)).matrix_linear_eq_lem_3254 y = tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt)) y := by
    have e := FilteredRingGrading.convex_measure_eq_lem_3122 (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • (z v).Y X)) y ≤ tensorLiouvilleDef_126 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef pt)).matrix_linear_eq_lem_3254 y := by
    rw [h_mem_hyp_3636, convex_measure_eq_lem_500, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ tensorLiouvilleDef_126 (((k : ℝ≥0) * t)⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 ((pt.1 : ℚ), (pt.2 : ℚ))).matrix_linear_eq_lem_3254) y
  rw [convex_measure_eq_lem_1146]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end ArtinDedekindLSeries.Filter.ConvexMeasureNs940
