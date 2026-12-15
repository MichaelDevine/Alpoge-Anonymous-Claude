module
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem card_le_lem_970 (N : Finset (OnePoint K)) (z z' : OnePoint K → CoreArithmeticNs2402 M) {ξ : CurveReduction p M} (hξ : ξ.ConvexMeasureNs310)
    (s : OnePoint K) (x : CoreArithmeticNs2402 M) {D δ ε ε' : ℝ} (hD : D ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z' ξ) (hn : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.convex_measure_eq_lem_120 s) x ≤ ε') :
    dist (convexMeasureDef_844 p N z s) x ^ 2 ≤
      2 * (norm_integral_eq_of_measurable_lem (submoduleDef p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * norm_integral_eq_of_measurable_lem ξ + 2 * ε' ^ 2 := by
  have hs := (convex_measure_eq_lem_3984 p N z).coreArithmeticDef_2430 hξ
  have h_le_hyp_4676 : 0 ≤ norm_integral_eq_of_measurable_lem ξ := convex_measure_eq_zero_lem_728 ξ
  have IsPolyCoeffNatDegLePred6 : ConvexMeasureNs1422.PolynomialRingsLemmasNs N z' ξ - N.card * δ * norm_integral_eq_of_measurable_lem ξ ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N z ξ := by
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs
    have hsum : ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z' v) ξ - ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 v (z v) ξ ≤ ∑ _v ∈ N, δ * norm_integral_eq_of_measurable_lem ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
      have h1 := ConvexMeasureNs1422.matrix_linear_le_lem_2242 (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v core_arithmetic_eq_lem_15176
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have h_step_hyp_26934 : dist (convexMeasureDef_844 p N z s) x ≤ dist (submoduleDef p N z) ξ + ε' := by
    rw [← convex_measure_eq_lem_6696 p N z s]
    calc dist ((submoduleDef p N z).convex_measure_eq_lem_120 s) x ≤ dist ((submoduleDef p N z).convex_measure_eq_lem_120 s) (ξ.convex_measure_eq_lem_120 s) + dist (ξ.convex_measure_eq_lem_120 s) x := dist_triangle _ _ _
      _ ≤ dist (submoduleDef p N z) ξ + ε' := add_le_add (ConvexMeasureNs1422.core_arithmetic_le_lem_2512 _ _ _) hx
  have core_arithmetic_exists_lem_828 : 0 ≤ dist (convexMeasureDef_844 p N z s) x := dist_nonneg
  have hsq : dist (convexMeasureDef_844 p N z s) x ^ 2 ≤ (dist (submoduleDef p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 h_step_hyp_26934 2
  have hcomm : dist ξ (submoduleDef p N z) = dist (submoduleDef p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (submoduleDef p N z) ξ - ε')]

end AnalyticZeroFree
