module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1348
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (N : Finset (OnePoint (ZMod p)))

theorem card_eq_of_zmod_lem_32 (y : M.F) (s : OnePoint (ZMod p)) : zmodDef_6 p N (fun _ => y) s = (N.card : ℝ≥0) • y := by
  have h := card_eq_of_sum_zmod_lem N (z := fun _ => (0 : M.F)) (V := y) s (by simp [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662 N s])
  simpa [ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662 N s] using h

theorem card_eq_lem_232 (y : M.F) : zmodDef_324 N (fun _ => y) = ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ ((N.card : ℝ≥0) • y) := by
  have H := convex_measure_prop_of_zmod_lem_242 N (fun _ => y)
  have hfin : (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) ((N.card : ℝ≥0) • y)).ConvexMeasureNs310 := by
    unfold ConvexMeasureNs1422.ConvexMeasureNs310
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_86]
    exact ENNReal.zero_ne_top
  refine (H.abs_le_lem_12 hfin ?_).symm
  have hn : norm_integral_eq_of_measurable_lem (zmodDef_324 N fun _ => y) = (N.card : ℝ) * norm_integral_eq_of_measurable_lem y := by
    unfold zmodDef_324
    rw [convex_measure_ne_lem_92 p _ _ (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (OnePoint.infty))]
    have e := card_eq_of_zmod_lem_32 N y OnePoint.infty
    unfold zmodDef_6 at e
    rw [e, convex_measure_eq_lem_6884]
    simp
  rw [ConvexMeasureNs1422.sum_le_lem_1438, Finset.sum_const, Finset.card_map, hn,
    ← convex_measure_eq_zero_lem_266 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) ((N.card : ℝ≥0) • y)), ConvexMeasureNs1422.convex_measure_eq_lem_4082, convex_measure_le_lem_1476, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266]
  simp only [nsmul_eq_mul, NNReal.coe_natCast]
  nlinarith [sq_nonneg ((N.card : ℝ) * norm_integral_eq_of_measurable_lem y)]

end AnalyticZeroFree.Cone.ConvexMeasureNs1348
