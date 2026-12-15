module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem swap (s w : OnePoint K) (ε : ℝ≥0) {g o₁ o₂ β β' : ℝ} {z₀ n' y y' : M.F} {ζ ω : CurveReduction p M}
    (h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs z₀ n') (hk : FilteredRingGrading.WittSubspacePointsNs4 z₀ n' y)
    (h_eq_hyp_1620 : ε * norm_integral_eq_of_measurable_lem y ^ 2 - g ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (z₀ ⊞₂ ε • y) ζ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z₀ ζ)
    (hζ : norm_integral_eq_of_measurable_lem ζ ^ 2 ≤ norm_integral_eq_of_measurable_lem y ^ 2 + o₁) (hω : ω.ConvexMeasureNs310) (hβ : β ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s z₀ ω - ω.matrix_linear_le_lem_12)
    (h_step_hyp_26934 : dist (ω.convex_measure_eq_lem_120 w) y' ≤ o₂) (hβ' : -β' ≤ tensorLiouvilleDef_126 y' n') :
    ε * tensorLiouvilleDef_126 ζ ω ≤ ε * tensorLiouvilleDef_126 y' y + β' - β + o₂ * (norm_integral_eq_of_measurable_lem z₀ + ε * norm_integral_eq_of_measurable_lem y) +
      norm_integral_eq_of_measurable_lem ω * √(ε ^ 2 * o₁ + 2 * ε * g) := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : M.F, z₁ = z₀ ⊞₂ ε • y := ⟨_, rfl⟩
  rw [← hz₁] at h_eq_hyp_1620
  have hε : (0 : ℝ) ≤ ε := ε.2
  have hdist : dist z₀ z₁ = ε * norm_integral_eq_of_measurable_lem y := by rw [hz₁, convex_measure_le_lem_3588, convex_measure_eq_lem_6884]
  have h_mem_hyp_3566 := ConvexMeasureNs1422.convex_measure_le_lem_2010 (ξ := ε • ζ) (η := ω) (s := s) (z := z₀) (z' := z₁)
  rw [ConvexMeasureNs1422.convex_measure_lt_lem_58, ConvexMeasureNs1422.convex_measure_lt_lem_58, convex_measure_eq_lem_6884, convex_measure_eq_lem_1146, hdist] at h_mem_hyp_3566
  have hsq : (ε * norm_integral_eq_of_measurable_lem y) ^ 2 + (ε * norm_integral_eq_of_measurable_lem ζ) ^ 2 - 2 * (ε * ConvexMeasureNs1422.convex_measure_le_lem_46 s z₁ ζ - ε * ConvexMeasureNs1422.convex_measure_le_lem_46 s z₀ ζ) ≤
      ε ^ 2 * o₁ + 2 * ε * g := by
    have h1 := mul_le_mul_of_nonneg_left hζ (sq_nonneg (ε : ℝ))
    have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_1620 hε
    nlinarith
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (convex_measure_eq_zero_lem_728 ω)
  have coreArithmeticDef_2740 := core_arithmetic_le_lem_5810 p s w z₁ hω
  have ho₂ : 0 ≤ o₂ := dist_nonneg.trans h_step_hyp_26934
  have hfy : tensorLiouvilleDef_126 (ω.convex_measure_eq_lem_120 w) z₁ - tensorLiouvilleDef_126 y' z₁ ≤ norm_integral_eq_of_measurable_lem z₁ * o₂ := by
    have h := convex_measure_le_lem_66 z₁ (ω.convex_measure_eq_lem_120 w) y'
    rw [convex_measure_eq_lem_500 z₁, convex_measure_eq_lem_500 z₁] at h
    exact h.trans (mul_le_mul_of_nonneg_left h_step_hyp_26934 (convex_measure_eq_zero_lem_728 _))
  have hnz : norm_integral_eq_of_measurable_lem z₁ ≤ norm_integral_eq_of_measurable_lem z₀ + ε * norm_integral_eq_of_measurable_lem y := by
    have hs := convex_measure_le_lem_3988 z₀ (ε • y)
    have hcs := (abs_le.mp (abs_le_lem_606 z₀ (ε • y))).2
    rw [← hz₁] at hs
    rw [convex_measure_eq_lem_6884] at hs hcs
    nlinarith [convex_measure_eq_zero_lem_728 z₀, convex_measure_eq_zero_lem_728 y, convex_measure_eq_zero_lem_728 z₁, mul_nonneg hε (convex_measure_eq_zero_lem_728 y)]
  have hfo : norm_integral_eq_of_measurable_lem z₁ * o₂ ≤ o₂ * (norm_integral_eq_of_measurable_lem z₀ + ε * norm_integral_eq_of_measurable_lem y) := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hnz ho₂
  have coreArithmeticDef_2274 : z₁ ⊞₂ n' = ε • y := by
    rw [hz₁, convex_measure_eq_lem_5090 z₀, FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_4070 h_eq_hyp_3362 (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3316 h_eq_hyp_3362 hk ε)]
  have prod_prop_lem := convex_measure_le_lem_3684 y' z₁ n'
  rw [coreArithmeticDef_2274, convex_measure_eq_lem_5064] at prod_prop_lem
  have hc : √(ε ^ 2 * o₁ + 2 * ε * g) * norm_integral_eq_of_measurable_lem ω = norm_integral_eq_of_measurable_lem ω * √(ε ^ 2 * o₁ + 2 * ε * g) := mul_comm _ _
  linarith

end AnalyticZeroFree.Field.PolynomialRingsNs2332
