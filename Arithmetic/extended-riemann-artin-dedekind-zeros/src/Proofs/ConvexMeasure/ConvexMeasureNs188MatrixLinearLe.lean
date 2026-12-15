module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasure836

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n r : ℕ}

theorem matrix_linear_le_lem_1874 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsConvexMeasureEqZeroPred4 n y) (hgy : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U)) {η : CurveReduction p W.M} (hη : ZmodStruct46 S n U Z v y η)
    {w : CurveReduction p W.M} (hw : w.ConvexMeasureNs310) {z₀ : W.M.F}
    (hz₀ : tensorLiouvilleDef_126 z₀ (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z₀) η) :
    tensorLiouvilleDef_126 η w ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (z₀ ⊞₂ zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) w -
      ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) z₀ w := by
  have hT : IsConvexMeasureEqPred56 n (convexMeasureDef_830 y U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy hU.measurableSet hUI
  have polynomial_rings_eq_lem_2624 : norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) ^ 2 = primeSumPrimeDef p n (convexMeasureDef_830 y U) (convexMeasureDef_830 y U) := by
    rw [← convex_measure_eq_lem_1360 S hT hT IsConvexMeasureExistsPred82 (some v)]
    show _ = tensorLiouvilleDef_126 (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v)
    unfold tensorLiouvilleDef_126
    rw [dist_self]
    ring
  have hN : norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) = norm_integral_eq_of_measurable_lem η := by
    have e : norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) ^ 2 = norm_integral_eq_of_measurable_lem η ^ 2 := polynomial_rings_eq_lem_2624.trans hη.finrank_abs_zmod_eq_lem.symm
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) := dist_nonneg
    have h_deriv_hyp_28 : 0 ≤ norm_integral_eq_of_measurable_lem η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have prod_prop_lem : ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) η + tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z₀) η ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (z₀ ⊞₂ zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) η := by
    rw [convex_measure_eq_lem_5090 z₀]
    exact ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := η) (s := Node2.IsConvexMeasureExistsPred2 p (some v)) (z := zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have h_step_hyp_26934 : ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) z₀ η ≤ tensorLiouvilleDef_126 z₀ (zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) := by
    have := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := η) (s := Node2.IsConvexMeasureExistsPred2 p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : norm_integral_eq_of_measurable_lem η * norm_integral_eq_of_measurable_lem η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) (z₀ ⊞₂ zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) η -
      ConvexMeasureNs1422.convex_measure_le_lem_46 (Node2.IsConvexMeasureExistsPred2 p (some v)) z₀ η := by
    have := hη.finrank_abs_zmod_eq_lem
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) = norm_integral_eq_of_measurable_lem η := by rw [convex_measure_le_lem_3588, hN]
  have h_mem_hyp_3566 := ConvexMeasureNs1422.matrix_linear_le_lem_1874 (ξ := η) (η := w) (s := Node2.IsConvexMeasureExistsPred2 p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at h_mem_hyp_3566
  rcases (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem η).lt_or_eq with hpos | witt_subspace_eq_zero_lem_174
  · exact le_of_mul_le_mul_left h_mem_hyp_3566 hpos
  · have h_lt_hyp_1032 : η = 0 := dist_eq_zero.1 witt_subspace_eq_zero_lem_174.symm
    have matrix_linear_exists_lem_1318 : zmodZmodDef_46 S n (convexMeasureDef_830 y U) Z v = 0 := dist_eq_zero.1 (hN.trans witt_subspace_eq_zero_lem_174.symm)
    rw [h_lt_hyp_1032, matrix_linear_exists_lem_1318, convex_measure_eq_lem_2852, sub_self]
    simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]

theorem convex_measure_le_of_zmod_lem_26 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsConvexMeasureEqZeroPred4 n y) (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U)) (hgy : IsPrimeLePred16 p (artinGaloisDef_1432 U) (convexMeasureDef_830 y U)) {η : CurveReduction p W.M}
    (hη : ZmodStruct46 S n U Z v y η) {w : CurveReduction p W.M} (hw : w.ConvexMeasureNs310) {z₀ : W.M.F}
    (hz₀ : tensorLiouvilleDef_126 z₀ (zmodDef_228 S n (convexMeasureDef_830 y U) Z) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z₀) η) :
    tensorLiouvilleDef_126 η w ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty (z₀ ⊞₂ zmodDef_228 S n (convexMeasureDef_830 y U) Z) w - ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty z₀ w := by
  have hT : IsConvexMeasureEqPred56 n (convexMeasureDef_830 y U) := ConvexMeasureNs2076.convex_measure_prop_of_measurable_lem_98 hy hU.measurableSet hUI
  have polynomial_rings_eq_lem_2624 : norm_integral_eq_of_measurable_lem (zmodDef_228 S n (convexMeasureDef_830 y U) Z) ^ 2 = primeSumPrimeDef p n (convexMeasureDef_830 y U) (convexMeasureDef_830 y U) := by
    rw [← convex_measure_eq_lem_1360 S hT hT IsConvexMeasureExistsPred82 none]
    show _ = tensorLiouvilleDef_126 (zmodDef_228 S n (convexMeasureDef_830 y U) Z) (zmodDef_228 S n (convexMeasureDef_830 y U) Z)
    unfold tensorLiouvilleDef_126
    rw [dist_self]
    ring
  have hN : norm_integral_eq_of_measurable_lem (zmodDef_228 S n (convexMeasureDef_830 y U) Z) = norm_integral_eq_of_measurable_lem η := by
    have e : norm_integral_eq_of_measurable_lem (zmodDef_228 S n (convexMeasureDef_830 y U) Z) ^ 2 = norm_integral_eq_of_measurable_lem η ^ 2 := polynomial_rings_eq_lem_2624.trans hη.finrank_abs_zmod_eq_lem.symm
    have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (zmodDef_228 S n (convexMeasureDef_830 y U) Z) := dist_nonneg
    have h_deriv_hyp_28 : 0 ≤ norm_integral_eq_of_measurable_lem η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have prod_prop_lem : ConvexMeasureNs1422.convex_measure_le_lem_46 (OnePoint.infty) (zmodDef_228 S n (convexMeasureDef_830 y U) Z) η + tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ z₀) η ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (OnePoint.infty) (z₀ ⊞₂ zmodDef_228 S n (convexMeasureDef_830 y U) Z) η := by
    rw [convex_measure_eq_lem_5090 z₀]
    exact ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := η) (s := OnePoint.infty) (z := zmodDef_228 S n (convexMeasureDef_830 y U) Z) (z' := z₀)
  have hcon := hη.prop_fld_408 hfy y hy hfy hgy
  have h_step_hyp_39576 : η.convex_measure_eq_lem_120 OnePoint.infty = zmodDef_228 S n (convexMeasureDef_830 y U) Z := by
    have h1 := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := η) (s := OnePoint.infty) (z := zmodDef_228 S n (convexMeasureDef_830 y U) Z)
    have h2 := ConvexMeasureNs1422.convex_measure_eq_lem_4080 (ξ := η) (s := OnePoint.infty)
    have hip : tensorLiouvilleDef_126 (zmodDef_228 S n (convexMeasureDef_830 y U) Z) (η.convex_measure_eq_lem_120 OnePoint.infty) = (norm_integral_eq_of_measurable_lem (zmodDef_228 S n (convexMeasureDef_830 y U) Z) ^ 2 +
        norm_integral_eq_of_measurable_lem (η.convex_measure_eq_lem_120 OnePoint.infty) ^ 2 - dist (zmodDef_228 S n (convexMeasureDef_830 y U) Z) (η.convex_measure_eq_lem_120 OnePoint.infty) ^ 2) / 2 := rfl
    have core_arithmetic_exists_lem_828 : dist (zmodDef_228 S n (convexMeasureDef_830 y U) Z) (η.convex_measure_eq_lem_120 OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.finrank_abs_zmod_eq_lem
      rw [h2] at hip
      nlinarith
    have hd : dist (zmodDef_228 S n (convexMeasureDef_830 y U) Z) (η.convex_measure_eq_lem_120 OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm core_arithmetic_exists_lem_828 (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have h_step_hyp_26934 : ConvexMeasureNs1422.convex_measure_le_lem_46 (OnePoint.infty) z₀ η ≤ tensorLiouvilleDef_126 z₀ (zmodDef_228 S n (convexMeasureDef_830 y U) Z) := by
    have := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [h_step_hyp_39576] at this
  have hΔ : norm_integral_eq_of_measurable_lem η * norm_integral_eq_of_measurable_lem η ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (OnePoint.infty) (z₀ ⊞₂ zmodDef_228 S n (convexMeasureDef_830 y U) Z) η -
      ConvexMeasureNs1422.convex_measure_le_lem_46 (OnePoint.infty) z₀ η := by
    have := hη.finrank_abs_zmod_eq_lem
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ zmodDef_228 S n (convexMeasureDef_830 y U) Z) = norm_integral_eq_of_measurable_lem η := by rw [convex_measure_le_lem_3588, hN]
  have h_mem_hyp_3566 := ConvexMeasureNs1422.matrix_linear_le_lem_1874 (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ zmodDef_228 S n (convexMeasureDef_830 y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at h_mem_hyp_3566
  rcases (dist_nonneg : 0 ≤ norm_integral_eq_of_measurable_lem η).lt_or_eq with hpos | witt_subspace_eq_zero_lem_174
  · exact le_of_mul_le_mul_left h_mem_hyp_3566 hpos
  · have h_lt_hyp_1032 : η = 0 := dist_eq_zero.1 witt_subspace_eq_zero_lem_174.symm
    have matrix_linear_exists_lem_1318 : zmodDef_228 S n (convexMeasureDef_830 y U) Z = 0 := dist_eq_zero.1 (hN.trans witt_subspace_eq_zero_lem_174.symm)
    rw [h_lt_hyp_1032, matrix_linear_exists_lem_1318, convex_measure_eq_lem_2852, sub_self]
    simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]

end ArtinDedekindLSeries.ConvexMeasureNs188

