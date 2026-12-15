module
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem wittSubspaceDef_534 (s : OnePoint K) (θ ε : ℝ≥0) (h_ne_zero_hyp_2022 : 0 < θ) (h_le_hyp_10488 : θ < 1) (hε : 0 < ε) {m o artinGaloisDef_346 : ℝ}
    {z₀ y : M.F} {ζ : CurveReduction p M}
    (h1 : m / θ - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (θ⁻¹ • z₀) ζ)
    (h2 : (ε / (1 - θ) : ℝ≥0) * norm_integral_eq_of_measurable_lem y ^ 2 - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s ((ε / (1 - θ)) • y) ζ)
    (h3 : tensorLiouvilleDef_126 z₀ y ≤ m) (h4 : dist (ζ.convex_measure_eq_lem_120 s) y ≤ artinGaloisDef_346) :
    ε * norm_integral_eq_of_measurable_lem y ^ 2 - o - norm_integral_eq_of_measurable_lem z₀ * artinGaloisDef_346 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 s (z₀ ⊞₂ ε • y) ζ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z₀ ζ := by
  have h_lt_hyp_768 : (θ : ℝ) < 1 := by exact_mod_cast h_le_hyp_10488
  have h_lt_hyp_1784 : (0 : ℝ) < θ := by exact_mod_cast h_ne_zero_hyp_2022
  have hsub : ((1 - θ : ℝ≥0) : ℝ) = 1 - θ := NNReal.coe_sub h_le_hyp_10488.le
  have coeff_ne_zero_of_val_lem : (1 - θ : ℝ≥0) ≠ 0 := by
    intro h
    have := congrArg (fun a : ℝ≥0 => (a : ℝ)) h
    simp only [hsub, NNReal.coe_zero] at this
    linarith
  have ht : (1 - (θ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hA : (1 - (1 - (θ : ℝ))).toNNReal = θ := by
    rw [sub_sub_cancel]; exact Real.toNNReal_coe
  have hB : (1 - (θ : ℝ)).toNNReal = 1 - θ := by
    rw [← hsub]; exact Real.toNNReal_coe
  have h_eq_hyp_6910 : CoreArithmeticNs176.polynomial_rings_eq_lem_2166 (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) = z₀ ⊞₂ ε • y := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_7098 _ _ ht, hA, hB, smul_smul, smul_smul, mul_inv_cancel₀ h_ne_zero_hyp_2022.ne',
      mul_div_cancel₀ _ coeff_ne_zero_of_val_lem, one_smul]
  have hcon := ConvexMeasureNs1422.matrix_linear_eq_lem_7412 (ξ := ζ) (s := s) (θ⁻¹ • z₀) ((ε / (1 - θ)) • y) (1 - (θ : ℝ)) ht
  simp only [sub_sub_cancel] at hcon
  rw [h_eq_hyp_6910] at hcon
  have h_step_hyp_26934 := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := ζ) (s := s) (z := z₀)
  have hlip := CoreArithmeticNs3666.convex_measure_le_lem_66 z₀ (ζ.convex_measure_eq_lem_120 s) y
  have h_eq_hyp_7488 : norm_integral_eq_of_measurable_lem z₀ * dist (ζ.convex_measure_eq_lem_120 s) y ≤ norm_integral_eq_of_measurable_lem z₀ * artinGaloisDef_346 :=
    mul_le_mul_of_nonneg_left h4 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 z₀)
  have hc : ((ε / (1 - θ) : ℝ≥0) : ℝ) = (ε : ℝ) / (1 - θ) := by
    rw [NNReal.coe_div, hsub]
  rw [hc] at h2
  have e1 : (θ : ℝ) * (m / θ - o) = m - θ * o := by
    field_simp
  have e2 : (1 - (θ : ℝ)) * ((ε : ℝ) / (1 - θ) * norm_integral_eq_of_measurable_lem y ^ 2 - o) = ε * norm_integral_eq_of_measurable_lem y ^ 2 - (1 - θ) * o := by
    have : (1 - (θ : ℝ)) ≠ 0 := by linarith
    field_simp
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left h1 h_lt_hyp_1784.le
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 - θ)
  rw [e1] at linear_recurrence_eq_lem_486
  rw [e2] at linear_recurrence_eq_lem_500
  linarith

end AnalyticZeroFree.Field.PolynomialRingsNs2332
