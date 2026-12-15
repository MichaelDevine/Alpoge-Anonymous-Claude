module
public import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticLePart2
public import Proofs.CoreArithmetic.ConvexMeasureNs1482CoreArithmeticLe
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmetic1354
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure92

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem ConvexMeasureNs1482.convex_measure_eq_lem_2562 (j : ℕ) {de e : ℝ} (hde : 0 < de) (he : 0 ≤ e) (coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL : ℝ) (i : ℕ) (μ : ℝ) :
    ConvexMeasureNs1482.IsConvexMeasureLePred22 j de e coreArithmeticDef_228 coreArithmeticDef_2504 h_mem_hyp_1832 h_eq_hyp_106 h_step_hyp_60490 lL i μ =
      max (min (4 * max (CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504 μ) e ((4 * j + 2) ^ 3) i - CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j) 0) 1 +
          min (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ) e ((4 * j + 2) ^ 3) i) 1 +
          min (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL μ) e ((4 * j + 2) ^ 3) i) 1 - 2) 0 := by
  unfold ConvexMeasureNs1482.IsConvexMeasureLePred22
  set x := CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 coreArithmeticDef_228 coreArithmeticDef_2504 μ) e ((4 * j + 2) ^ 3) i - CoreArithmeticNs3406.card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) j with h_step_hyp_6264
  set B := min (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_mem_hyp_1832 h_eq_hyp_106 μ) e ((4 * j + 2) ^ 3) i) 1 with h_step_hyp_21066
  set C := min (20 / de * CoreArithmeticNs3406.card_exists_lem_2 (ConvexMeasureNs1482.wittSubspaceDef_534 h_step_hyp_60490 lL μ) e ((4 * j + 2) ^ 3) i) 1 with h_step_hyp_33144
  have hB : B ≤ 1 := min_le_right _ _
  have hC : C ≤ 1 := min_le_right _ _
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]
  · have h1 : min (4 * x) 1 ≤ 4 * x := min_le_left _ _
    have h2 : min (4 * max x 0) 1 ≤ 0 := by
      rw [max_eq_right hx.le]
      simp
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]

end AnalyticZeroFree
