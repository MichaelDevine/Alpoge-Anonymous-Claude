module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart12
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2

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
  have log_eventually_lem_8 : dist (p ⊞₂ y) p' ^ 2 ≤ dist p p' ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 - 2 * (tensorLiouvilleDef_126 p' y - tensorLiouvilleDef_126 p y) := by
    rw [abs_le_lem_16, convex_measure_le_lem_3988, abs_le_lem_16 p p', convex_measure_eq_lem_500 (p ⊞₂ y) p', convex_measure_eq_lem_500 p p']; linarith [convex_measure_le_lem_3684 p' p y]
  have hm := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le log_eventually_lem_8) (convex_measure_eq_zero_lem_728 y')
  linarith [convex_measure_le_lem_3684 y' p y, convex_measure_le_lem_66 y' (p ⊞₂ y) p', convex_measure_eq_lem_500 y y', convex_measure_eq_lem_500 p y', convex_measure_eq_lem_500 p' y']

namespace CoreArithmeticNs2430
variable (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

def convex_measure_eq_lem_368 (z z' : M.F) (q : ℕ) : ℝ := tensorLiouvilleDef_126 (convexMeasureDef_428 z' q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) - tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)

theorem tendsto_eq_lem_220 (z z' : M.F) :
    Tendsto (fun q : ℕ => c.convex_measure_eq_lem_368 hg z z' q / q) atTop (𝓝 (c.convex_measure_le_lem_46 g z' - c.convex_measure_le_lem_46 g z)) := by
  refine ((c.tendsto_eq_lem_384 hg z').sub (c.tendsto_eq_lem_384 hg z)).congr fun q => by
    rw [convex_measure_eq_lem_368, ← sub_div]; ring_nf
end CoreArithmeticNs2430

theorem ConvexMeasureNs1432.convex_measure_le_of_tendsto_lem_10 {u v : ℕ → ℝ} {a b : ℝ} (hu : Tendsto (fun q : ℕ => u q / q) atTop (𝓝 a))
    (core_arithmetic_eq_lem_15176 : Tendsto (fun q : ℕ => v q / q) atTop (𝓝 b)) (h : ∀ q, u q ≤ v q) : a ≤ b :=
  le_of_tendsto_of_tendsto' hu core_arithmetic_eq_lem_15176 fun q => div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

theorem ConvexMeasureNs1432.tendsto_prop_lem_24 (a : ℝ) : Tendsto (fun q : ℕ => q * a / q) atTop (𝓝 a) :=
  tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun _ hq =>
    (mul_div_cancel_left₀ a (Nat.cast_ne_zero.2 hq)).symm

theorem ConvexMeasureNs1432.convex_measure_eq_lem_7582 (q : ℕ) (a b : ℝ) : √q * a * (√q * b) = q * (a * b) := by
  rw [show √q * a * (√q * b) = (√q * √q) * (a * b) by ring, Real.mul_self_sqrt (Nat.cast_nonneg _)]

end ConvexMeasureNs2026
end PlacedTensorLiouville
