module
public import Proofs.ConvexMeasure.FullConvexMeasureEq
public import Proofs.ConvexMeasure.IsSaturatedConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.IsSaturated

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

theorem convex_measure_prop_of_zmod_lem_240 (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r)
    (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : CoreArithmeticNs2290 p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (h_mem_hyp_1110 : ∀ k ≤ r, IsConvexMeasureLePred118 δ (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (core_arithmetic_eq_lem_18000 r k (CoreArithmeticNs1482 r (r - k) k f))) (core_arithmetic_eq_lem_134 S n ϖ r 0 f))
    (h0 : ∀ E : towerBound → Fin (r + 1) → ZMod (p ^ n), MatrixLinearNs1134 E → norm_integral_eq_of_measurable_lem (absDef_564 (core_arithmetic_eq_lem_134 S n ϖ r 0 f E)) ≤ δ)
    {E : towerBound → Fin (r + 1) → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    dist (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) ≤
      100 * (r + 1) * (δ + √(δ * (r * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) + r * √((r + 1) * n * Real.log p) + r + 1))) := by
  have hsq := ArtinDedekindLSeries.Full.convex_measure_prop_of_zmod_lem_298 S hW hp hr hpr hn hϖ hf hδ h_mem_hyp_1110 h0 hE
  have hhk : norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) ≤ norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) +
      dist (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) := by
    show dist (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) 0 ≤ dist (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) 0 +
      dist (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E)
    linarith [dist_triangle (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) 0]
  have h_step_hyp_39898 : norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) ≤ 6 * r * √((r + 1) * n * Real.log p) := by
    have h := AnalyticZeroFree.Cone.log_card_le_lem_150 S (A := IsPolynomialRingsExistsPred124 r f) (fun α => ArtinDedekindLSeries.IsSaturated.convex_measure_eq_lem_6300 hf α)
      (ϱ := 6 * (r : ℝ≥0)) ?_ hE
    · simp only [Fintype.card_fin] at h
      push_cast at h
      exact h
    · intro α μ _
      simp only [IsPolynomialRingsExistsPred124]
      split_ifs
      · have core_arithmetic_eq_lem_23628 : 5 * r + (r - ((α : ℕ) + 0)) - ((α : ℕ) + 0 + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast core_arithmetic_eq_lem_23628
      · positivity
  set d := dist (core_arithmetic_eq_lem_134 S n ϖ r 0 f E) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) with hd
  set M := norm_integral_eq_of_measurable_lem (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (IsPolynomialRingsExistsPred124 r f) E) with hM
  set CoreArithmeticNs2252 := norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W E) with hFn
  set R := √((r + 1) * n * Real.log p) with hR
  set G := (r : ℝ) * CoreArithmeticNs2252 + r * R + r + 1 with hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_9108 : 0 ≤ CoreArithmeticNs2252 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
  have h_step_hyp_14068 : 0 ≤ R := Real.sqrt_nonneg _
  have core_arithmetic_exists_lem_828 : 0 ≤ d := dist_nonneg
  have h_ne_zero_hyp_1506 : 0 ≤ G := by positivity
  have ha0 : 0 ≤ 10 * ((r : ℝ) + 1) * δ := by positivity
  set a := 10 * ((r : ℝ) + 1) * δ with ha
  set b := a * (10 * r * CoreArithmeticNs2252 + 2 * M + (r + 1) * δ) with hb
  have h1 : d ^ 2 ≤ a * d + b := by
    have := mul_le_mul_of_nonneg_left hhk ha0
    nlinarith
  have hs : 10 * r * CoreArithmeticNs2252 + 2 * M + (r + 1) * δ ≤ 12 * G := by
    have : ((r : ℝ) + 1) * δ ≤ (r : ℝ) + 1 := by nlinarith
    have : 10 * (r : ℝ) * CoreArithmeticNs2252 ≤ 12 * (r * CoreArithmeticNs2252) := by nlinarith [mul_nonneg hr0 h_le_hyp_9108]
    nlinarith [mul_nonneg hr0 h_step_hyp_14068]
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by
    have : 0 ≤ M := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _
    positivity
  have hq : d ≤ a + √b := by
    by_contra hc
    push_neg at hc
    have finrank_le_lem_260 := Real.sqrt_nonneg b
    have h_step_hyp_56404 := Real.sq_sqrt polynomial_rings_eq_lem_496
    nlinarith [mul_pos (lt_of_le_of_lt (add_nonneg ha0 finrank_le_lem_260) hc) (sub_pos.2 hc),
      mul_nonneg finrank_le_lem_260 (sub_nonneg.2 (le_trans (le_add_of_nonneg_left ha0) hc.le))]
  have hb' : b ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := by
    have e1 : b ≤ a * (12 * G) := mul_le_mul_of_nonneg_left hs ha0
    have e2 : 0 ≤ δ * G := mul_nonneg hδ h_ne_zero_hyp_1506
    have matrix_linear_eq_lem_9940 : 120 * ((r : ℝ) + 1) ≤ (100 * ((r : ℝ) + 1)) ^ 2 := by nlinarith
    calc b ≤ a * (12 * G) := e1
      _ = 120 * ((r : ℝ) + 1) * (δ * G) := by rw [ha]; ring
      _ ≤ (100 * ((r : ℝ) + 1)) ^ 2 * (δ * G) := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 e2
  have finrank_le_lem_260 : √b ≤ 100 * ((r : ℝ) + 1) * √(δ * G) := by
    calc √b ≤ √((100 * ((r : ℝ) + 1)) ^ 2 * (δ * G)) := Real.sqrt_le_sqrt hb'
      _ = 100 * ((r : ℝ) + 1) * √(δ * G) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have prop_fld_1970 : a ≤ 100 * ((r : ℝ) + 1) * δ := by rw [ha]; nlinarith
  calc d ≤ a + √b := hq
    _ ≤ 100 * ((r : ℝ) + 1) * δ + 100 * ((r : ℝ) + 1) * √(δ * G) := add_le_add prop_fld_1970 finrank_le_lem_260
    _ = 100 * (r + 1) * (δ + √(δ * (r * CoreArithmeticNs2252 + r * R + r + 1))) := by rw [hG]; ring

end ArtinDedekindLSeries.Full.ConvexMeasureNs392
