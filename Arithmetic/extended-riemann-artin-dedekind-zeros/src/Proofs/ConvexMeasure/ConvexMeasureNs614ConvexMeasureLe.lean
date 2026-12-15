module
public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureConeNs20ConeConvexMeasureLe
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs614

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_le_lem_1778 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((PolynomialRingsNs52.card_prop_lem_8 1 y).Y X) ^ 2 ≤ tensorLiouvilleDef_126 (y.Y X) ((PolynomialRingsNs52.card_prop_lem_8 1 y).Y X) := by
  show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) ^ 2 ≤ tensorLiouvilleDef_126 (y.Y X) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X))
  have hfX : ConvexMeasureConeNs2 X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hfw : ConvexMeasureConeNs2 X (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) := convex_measure_le_lem_1146 hX.1 hfX 1
  have h_step_hyp_38742 : ConvexMeasureNs956 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) := ConvexMeasureConeNs2.convex_measure_eq_lem_7594 hfw hX.1
  have hpc := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
  have core_arithmetic_exists_lem_718 : tensorLiouvilleDef_126 (y.Y X ⊞₂ (1 : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) =
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) ^ 2 := by
    rw [abs_le_lem_1736 hB hfX 1]
    exact hpc.2.1
  have complex_analytic_eq_lem_858 : B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 ⊞₂ B.top w.A.toConvexMeasureNs210 = 0 := by
    rw [convex_measure_eq_lem_5090]
    exact WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have hp : ConvexMeasureNs1122 (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) (B.top w.A.toConvexMeasureNs210) (y.Y X) := by
    have h := ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (W := w.A.toConvexMeasureNs210) (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 complex_analytic_eq_lem_858 hp 0 1).2
  rw [zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hsplit
  have h_le_hyp_14574 : 0 ≤ tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary towerBound)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : MatrixLinearNs1134 (e ∘ X) := MatrixLinearNs1134.comp hX (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
    have hF : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (e ∘ X) :=
      convex_measure_eq_lem_5488 (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact convex_measure_le_lem_1746 convex_measure_eq_lem_1964 convex_measure_eq_lem_2336 hX' h_step_hyp_38742
  have hb := convex_measure_le_lem_3684 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210)
    ((1 : ℝ≥0) • B.top w.A.toConvexMeasureNs210)
  rw [hsplit, convex_measure_eq_lem_500 _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210), core_arithmetic_exists_lem_718,
    convex_measure_eq_lem_500 _ ((1 : ℝ≥0) • B.top w.A.toConvexMeasureNs210), convex_measure_eq_lem_1146, WittSubspaceNs122.Is.top (W := w.A.toConvexMeasureNs210) hB,
    convex_measure_eq_lem_500 _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg h_le_hyp_14574]

end ArtinDedekindLSeries.Filter.ConvexMeasureNs614
