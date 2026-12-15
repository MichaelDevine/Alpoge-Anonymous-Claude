module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs638

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private theorem convex_measure_eq_lem_3850 {Γ : Type} [Fintype Γ] (θ : ℝ≥0) {X : towerBound → Γ} (hX : MatrixLinearNs1134 X)
    {v : w.A.M.F} (core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 X v) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (v ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) = v := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have h_mem_hyp_1680 : ConvexMeasureConeNs2 X (θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := (closed_abs_eq_lem_2 X).1.smul θ _ (convex_measure_eq_lem_6708 hX.1)
  have hu : ConvexMeasureConeNs2 X (v ⊞₂ θ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X) := (closed_abs_eq_lem_2 X).1.box _ core_arithmetic_eq_lem_15176 _ h_mem_hyp_1680
  rw [abs_le_lem_1736 hB hu θ, ← WittSubspaceNs122.Is.top (W := w.A.toConvexMeasureNs210) hB]
  have complex_analytic_eq_lem_858 : B.top w.A.toConvexMeasureNs210 ⊞₂ B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 = 0 := WittSubspaceNs122.matrix_linear_eq_lem_3368 B
  have hp : ConvexMeasureNs1122 (B.top w.A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210) v :=
    ConvexMeasureNs878.convex_measure_eq_zero_lem_62 (ConvexMeasureNs878.convex_measure_eq_lem_4428 hB core_arithmetic_eq_lem_15176)
  have h1 := (ConvexMeasureNs1122.convex_measure_eq_lem_7110 complex_analytic_eq_lem_858 hp 0 θ).2
  rw [zero_add, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at h1
  rw [h1]
  exact CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 X).1 (closed_abs_eq_lem_2 X).2 core_arithmetic_eq_lem_15176 (fun v _ => le_rfl) (convex_measure_eq_zero_lem_266 _).ge

theorem convex_measure_prop_lem_568 {Γ : Type} [Fintype Γ] (y : ConvexMeasureNs1988 w Γ) (K : ℝ≥0) :
    PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.card_prop_lem_8 K (PolynomialRingsNs52.add (y.smul K) (ConvexMeasureNs1988.coreArithmeticDef_2316 K))) (y.smul K) 0 := by
  intro X hX
  have core_arithmetic_eq_lem_15176 : ConvexMeasureConeNs2 X ((y.smul K).Y X) := (y.smul K).fix X hX
  have h : (PolynomialRingsNs52.card_prop_lem_8 K (PolynomialRingsNs52.add (y.smul K) (ConvexMeasureNs1988.coreArithmeticDef_2316 K))).Y X = (y.smul K).Y X :=
    convex_measure_eq_lem_3850 K hX core_arithmetic_eq_lem_15176
  rw [h, dist_self]

end ArtinDedekindLSeries.Filter.ConvexMeasureNs638
