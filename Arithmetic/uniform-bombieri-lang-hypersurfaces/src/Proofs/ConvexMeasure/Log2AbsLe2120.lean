import Proofs.CoreArithmetic.Log2CoreArithmeticEqPart4
import Proofs.ComplexAnalytic.ComplexAnalyticNs132ComplexAnalyticFrequently
import Proofs.MatrixLinear.MatrixLinearNs998MatrixLinearEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs802PolynomialRingsLe
import Proofs.ConvexMeasure.ConvexMeasureNs1824Matrix20

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic.Log2

private lemma abs_le_lem_2120 {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem convex_measure_eq_lem_6444 : IsCoreArithmeticEqPred2368 := by
  intro hL hG h_eq_hyp_4872 h_step_hyp_47220 N n C δ φ hφ
  refine ⟨⟨fun y => ConvexMeasureNs1824.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    MatrixLinearNs998.deriv_eq_lem_602 hL h_eq_hyp_4872 C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => ConvexMeasureNs1824.cont_eq_lem_350 C δ hφ V
    unfold ConvexMeasureNs1824.matrixDef_20
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, sumDef_264⟩ := ConvexMeasureNs1824.matrix_eq_lem_1170 hL h_eq_hyp_4872 C δ hφ hy
    have hq : Matrix.of (ConvexMeasureNs1824.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V) = A := by
      rw [← ConvexMeasureNs1824.matrix_eq_lem_1696 hA]; congr 2; funext V; exact sumDef_264 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (ConvexMeasureNs1824.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.sum_eq_lem_32 δ φ y V = convexMeasureDef_116 (Matrix.of (ConvexMeasureNs1824.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V)) V
      rw [hq, sumDef_264]
  · obtain ⟨b, hb⟩ := ConvexMeasureNs802.witt_subspace_exists_lem_6 hL h_eq_hyp_4872 h_step_hyp_47220 C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have h_ne_zero_hyp_1932 : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨h_step_hyp_20040, hV⟩ := hb y hy
    refine ⟨h_step_hyp_20040.trans h_ne_zero_hyp_1932, fun V => ⟨?_, ?_, fun c a hc => ConvexMeasureNs802.convex_measure_eq_lem_4334 hL h_eq_hyp_4872 C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ matrixNormDef y V := (((h_eq_hyp_4872 N 0).2 y hy.1).2 V).2.1
      exact abs_le_lem_2120 hf (hV V).1 (hV V).2
    · have hf : 0 ≤ matrixNormDef y V := (((h_eq_hyp_4872 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1932 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.logDef_16 δ φ (X t) (c t)) z := fun z hz =>
      (MatrixLinearNs998.deriv_eq_lem_602 hL h_eq_hyp_4872 C δ hφ X c z (hX z hz) (hc z hz)
        (ComplexAnalyticNs132.complex_analytic_eventually_of_analytic_lem_2 h_eq_hyp_4872 C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, MatrixLinearClassesNs.derivLogNormDef]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(MatrixLinearNs998.deriv_eq_lem_602 hL h_eq_hyp_4872 C δ hφ X c z (hX z hz') (hc z hz')
        (ComplexAnalyticNs132.complex_analytic_eventually_of_analytic_lem_2 h_eq_hyp_4872 C.toPair hX hc hB hz')).2]

end Arithmetic2.Hyperbolic.Log2
