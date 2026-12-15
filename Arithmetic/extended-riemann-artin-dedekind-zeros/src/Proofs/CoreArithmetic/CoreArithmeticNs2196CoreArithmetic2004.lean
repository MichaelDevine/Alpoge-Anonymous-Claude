module

public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart20

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2196

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.CoreArithmeticNs3666

theorem core_arithmetic_prop_lem_2004 (w : AnalyticZeroFree.CombinatoricsGraphNs232) {x x' : w.A.M.F} {R R' B B' e e' δ S K ε b : ℝ}
    (hx : w.ConvexMeasureNs14 x R B e) (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S)
    (hS' : R' + 2 * δ ≤ S) (hK : 0 < K) (ω : ConvexMeasureNs10)
    (h : ω.ConvexMeasureNs2124 ε fun P => b ≤ tensorLiouvilleDef_126 (w.A.primeDef_126 P x) (w.A.primeDef_126 P x')) (prop_fld_734 : ε < 1)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    b - ((norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem x') * (2 * (e + e' + 4 * δ) + √(8 * S * K)) +
      (2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 / 2) ≤ tensorLiouvilleDef_126 x x' := by
  have he : 0 ≤ e := by obtain ⟨y, -, hy⟩ := hx; exact dist_nonneg.trans hy
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ e' := by obtain ⟨y, -, hy⟩ := hx'; exact dist_nonneg.trans hy
  have hn := convex_measure_eq_zero_lem_728 x
  have hn' := convex_measure_eq_zero_lem_728 x'
  set A := norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem x' ^ 2 with hA
  obtain ⟨P, -, hP⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω h prop_fld_734
  have h_mvpoly_poly_mem_hyp_4 : 2 * b ≤ A := by
    have h1 := le_abs_self (tensorLiouvilleDef_126 (w.A.primeDef_126 P x) (w.A.primeDef_126 P x'))
    have h2 := abs_le_lem_606 (w.A.primeDef_126 P x) (w.A.primeDef_126 P x')
    rw [MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584] at h2
    nlinarith [sq_nonneg (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem x')]
  set η := min (√(A - 2 * b)) (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem x') with hη
  have h_lt_hyp_1032 : 0 ≤ η := le_min (Real.sqrt_nonneg _) (by linarith)
  have h_le_hyp_522 : η ^ 2 ≤ A - 2 * b := by
    have h1 : η ≤ √(A - 2 * b) := min_le_left _ _
    have h2 := pow_le_pow_left₀ h_lt_hyp_1032 h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have h_le_hyp_12562 : η ≤ norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem x' := min_le_right _ _
  have h_step_hyp_26672 : ω.ConvexMeasureNs2124 ε fun P => dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') ≤ η := by
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h le_rfl ?_
    intro Q _ hQ
    refine le_min ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      rw [abs_le_lem_16, MatrixLinearNs110.convex_measure_eq_lem_3584, MatrixLinearNs110.convex_measure_eq_lem_3584]
      linarith
    · have := dist_triangle (w.A.primeDef_126 Q x) 0 (w.A.primeDef_126 Q x')
      have e1 : dist (w.A.primeDef_126 Q x) 0 = norm_integral_eq_of_measurable_lem x := by
        rw [← MatrixLinearNs110.convex_measure_eq_lem_3584 Q x]; rfl
      have e2 : dist 0 (w.A.primeDef_126 Q x') = norm_integral_eq_of_measurable_lem x' := by
        rw [dist_comm, ← MatrixLinearNs110.convex_measure_eq_lem_3584 Q x']; rfl
      linarith
  have hd := w.sqrt_le_of_card_lem hx hx' hδ hS hS' hK ω h_step_hyp_26672 hε
  set PolynomialRingsNs1206 := 2 * (e + e' + 4 * δ) + √(8 * S * K) with h_step_hyp_4904
  have h_le_hyp_8754 : 0 ≤ PolynomialRingsNs1206 := by have := Real.sqrt_nonneg (8 * S * K); linarith
  have core_arithmetic_exists_lem_828 := dist_nonneg (x := x) (y := x')
  have hd' : dist x x' ≤ η + PolynomialRingsNs1206 := by rw [h_step_hyp_4904]; linarith [hd]
  have h_le_hyp_7908 : dist x x' ^ 2 ≤ (η + PolynomialRingsNs1206) ^ 2 := pow_le_pow_left₀ core_arithmetic_exists_lem_828 hd' 2
  have hip : dist x x' ^ 2 = A - 2 * tensorLiouvilleDef_126 x x' := by rw [abs_le_lem_16]
  have h_step_hyp_10702 : η * PolynomialRingsNs1206 ≤ (norm_integral_eq_of_measurable_lem x + norm_integral_eq_of_measurable_lem x') * PolynomialRingsNs1206 := mul_le_mul_of_nonneg_right h_le_hyp_12562 h_le_hyp_8754
  nlinarith

end ArtinDedekindLSeries.PolynomialRingsNs34.CoreArithmeticNs2196
