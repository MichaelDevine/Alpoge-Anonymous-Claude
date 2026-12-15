module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrable

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureNs1432.convex_measure_eq_lem_7652 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (p p' y y' : X) :
    tensorLiouvilleDef_126 y y' - √(dist p p' ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * (tensorLiouvilleDef_126 p' y - tensorLiouvilleDef_126 p y)) * norm_integral_eq_of_measurable_lem y' ≤ tensorLiouvilleDef_126 p' y' - tensorLiouvilleDef_126 p y' := by
  have sum_ne_zero_of_abs_lem : dist (p ⊞₂ y) p' ≤ √(dist p p' ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * (tensorLiouvilleDef_126 p' y - tensorLiouvilleDef_126 p y)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have := convex_measure_le_lem_3684 p' p y
    rw [abs_le_lem_16, abs_le_lem_16, convex_measure_le_lem_3988, convex_measure_eq_lem_500 _ p', convex_measure_eq_lem_500 p p']
    linarith
  have h₁ := (convex_measure_le_lem_66 y' _ _).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem (convex_measure_eq_zero_lem_728 y'))
  have h₂ := convex_measure_le_lem_3684 y' p y
  rw [convex_measure_eq_lem_500 y y', convex_measure_eq_lem_500 p' y', convex_measure_eq_lem_500 p y']
  linarith

namespace CoreArithmeticNs2430
variable (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def convex_measure_eq_lem_368 (z z' : M.F) (q : ℕ) : ℝ := tensorLiouvilleDef_126 (convexMeasureDef_428 z' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)

theorem tendsto_eq_lem_220 (z z' : M.F) :
    Tendsto (fun q : ℕ => c.convex_measure_eq_lem_368 hg z z' q / q) atTop (𝓝 (c.convex_measure_le_lem_46 g z' - c.convex_measure_le_lem_46 g z)) := by
  simpa only [convex_measure_eq_lem_368, ← sub_div, sub_sub_sub_cancel_right] using (c.tendsto_eq_lem_384 hg z').sub (c.tendsto_eq_lem_384 hg z)
end CoreArithmeticNs2430

theorem ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (core_arithmetic_eq_lem_15176 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu core_arithmetic_eq_lem_15176 fun q => div_le_div_of_nonneg_right (h q) q.cast_nonneg

theorem ConvexMeasureNs1432.tendsto_prop_lem_24 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [mul_div_cancel_left₀ _ (by positivity)]

theorem ConvexMeasureNs1432.convex_measure_eq_lem_7582 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [mul_mul_mul_comm, Real.mul_self_sqrt q.cast_nonneg]

end ConvexMeasureNs2026
end PlacedTensorLiouville
