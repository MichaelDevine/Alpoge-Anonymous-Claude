import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1296PolynomialRingsLe
import Proofs.ConvexMeasure.ConvexMeasureNs2042Matrix20
import Proofs.ComplexAnalytic.ComplexAnalyticNs46ComplexAnalyticFrequently
import Proofs.MatrixLinear.MatrixLinearNs2100MatrixLinearEq

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace Arithmetic2.Hyperbolic

theorem convex_measure_eq_lem_6444 : IsCoreArithmeticEqPred2368 := by
  intro hL hG h_eq_hyp_4872 h_step_hyp_47220 N n C δ φ hφ
  refine ⟨⟨fun y => ConvexMeasureNs2042.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    MatrixLinearNs2100.deriv_eq_lem_602 hL h_eq_hyp_4872 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => ConvexMeasureNs2042.cont_eq_lem_350 C δ hφ V
    unfold ConvexMeasureNs2042.matrixDef_20
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, sumDef_264⟩ := ConvexMeasureNs2042.matrix_eq_lem_1170 hL h_eq_hyp_4872 C δ hφ hy
    have hq : Matrix.of (ConvexMeasureNs2042.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V) = A := by
      rw [← ConvexMeasureNs2042.matrix_eq_lem_1696 hA]; congr 2; funext V; exact sumDef_264 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (ConvexMeasureNs2042.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.sum_eq_lem_32 δ φ y V = convexMeasureDef_116 (Matrix.of (ConvexMeasureNs2042.matrixDef_20 fun V => C.sum_eq_lem_32 δ φ y V)) V
      rw [hq, sumDef_264]
  · obtain ⟨b, hb⟩ := ConvexMeasureNs1296.witt_subspace_exists_lem_6 hL h_eq_hyp_4872 h_step_hyp_47220 C hφ
    have h_ne_zero_hyp_1932 : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨h_step_hyp_20040, hV⟩ := hb y hy
    refine ⟨h_step_hyp_20040.trans h_ne_zero_hyp_1932, fun V => ⟨?_, ?_, fun c a hc => ConvexMeasureNs1296.convex_measure_eq_lem_4334 hL h_eq_hyp_4872 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ matrixNormDef y V := (((h_eq_hyp_4872 N 0).2 y hy.1).2 V).2.1
      unfold MatrixLinearClassesNs.sum_eq_lem_32
      calc |(1 + δ) * convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V - ((n : ℝ) + 1 - δ) * matrixNormDef y V + derivDef_60 φ y V|
          ≤ |1 + δ| * |convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V| + |(n : ℝ) + 1 - δ| * matrixNormDef y V + |derivDef_60 φ y V| := by
            have h1 := abs_add_le ((1 + δ) * convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V - ((n : ℝ) + 1 - δ) * matrixNormDef y V)
              (derivDef_60 φ y V)
            have h2 := abs_sub ((1 + δ) * convexMeasureDef_116 (Matrix.of (C.matrix_linear_dvd_of_ideal_prime_lem y)) V) (((n : ℝ) + 1 - δ) * matrixNormDef y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * matrixNormDef y V) + |(n : ℝ) + 1 - δ| * matrixNormDef y V + b * matrixNormDef y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ matrixNormDef y V := (((h_eq_hyp_4872 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1932 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => logDef_16 δ φ (X t) (B t)) z := fun z hz =>
      (MatrixLinearNs2100.deriv_eq_lem_602 hL h_eq_hyp_4872 C δ hφ X B z (hX z hz) (hB z hz)
        (ComplexAnalyticNs46.complex_analytic_eventually_of_analytic_lem h_eq_hyp_4872 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, MatrixLinearClassesNs.derivLogNormDef]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(MatrixLinearNs2100.deriv_eq_lem_602 hL h_eq_hyp_4872 C δ hφ X B z (hX z hz') (hB z hz')
        (ComplexAnalyticNs46.complex_analytic_eventually_of_analytic_lem h_eq_hyp_4872 C.toCone hX hB hF hz')).2]

end Arithmetic2.Hyperbolic
