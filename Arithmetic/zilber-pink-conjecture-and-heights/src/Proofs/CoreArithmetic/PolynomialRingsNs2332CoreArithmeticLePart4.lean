module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree.Field.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem core_arithmetic_le_lem_492 (w : OnePoint K) (t : ℝ≥0) {F : M.F} {hb : CurveReduction p M} (hfin : hb.ConvexMeasureNs310)
    {D o o' h_step_hyp_35908 MatrixLinearStruct286 S : ℝ} (h0 : D - o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : K) : OnePoint K) (t • F) hb + MatrixLinearStruct286)
    (hw : tensorLiouvilleDef_126 (hb.convex_measure_eq_lem_120 w) F ≤ o') (matrix_linear_eq_lem_5466 : hb.matrix_linear_le_lem_12 + S ≤ D + o) (hS : h_step_hyp_35908 ≤ S) :
    h_step_hyp_35908 ≤ MatrixLinearStruct286 + 2 * o + t * o' := by
  have h1 := core_arithmetic_le_lem_5810 p ((0 : K) : OnePoint K) w (t • F) hfin
  have h2 : tensorLiouvilleDef_126 (hb.convex_measure_eq_lem_120 w) (t • F) = t * tensorLiouvilleDef_126 (hb.convex_measure_eq_lem_120 w) F := convex_measure_eq_lem_5064 _ _ _
  have h3 : (t : ℝ) * tensorLiouvilleDef_126 (hb.convex_measure_eq_lem_120 w) F ≤ t * o' := mul_le_mul_of_nonneg_left hw t.2
  linarith

end AnalyticZeroFree.Field.PolynomialRingsNs2332
