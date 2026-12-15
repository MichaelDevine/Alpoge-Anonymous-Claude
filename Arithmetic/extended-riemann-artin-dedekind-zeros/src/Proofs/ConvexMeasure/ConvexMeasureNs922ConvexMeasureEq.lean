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
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_lem_3270 (Z : towerBound → Γ) (c : ℝ≥0) (z : w.A.M.F) : absDef_484 Z (c • z) = c • absDef_484 Z z := by
  have hp := convex_measure_le_of_closed_lem (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 z
  have hp1 : ConvexMeasureConeNs2 Z (absDef_484 Z z) := hp.1
  have hp2 : tensorLiouvilleDef_126 z (absDef_484 Z z) = norm_integral_eq_of_measurable_lem (absDef_484 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, ConvexMeasureConeNs2 Z u → tensorLiouvilleDef_126 z u ≤ tensorLiouvilleDef_126 (absDef_484 Z z) u := fun u hu => hp.2.2.1 u hu
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 (closed_abs_eq_lem_2 Z).1 (closed_abs_eq_lem_2 Z).2 ((closed_abs_eq_lem_2 Z).1.smul c _ hp1)
    (fun v core_arithmetic_eq_lem_15176 => ?_) ?_
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp3 v core_arithmetic_eq_lem_15176) (NNReal.coe_nonneg c)
  · rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_le_lem_1476, hp2]
    exact le_of_eq (by ring)

theorem convex_measure_eq_lem_5910 {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) {u : w.A.M.F} (hu : ConvexMeasureConeNs2 X u) (θ c : ℝ≥0) :
    core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (c * θ) (c • u) = c • core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ u := by
  obtain ⟨B, hB⟩ := CombinatoricsGraphVarNs.matrix_linear_eq_lem_10900 hX
  have hcu : ConvexMeasureConeNs2 X (c • u) := (closed_abs_eq_lem_2 X).1.smul c _ hu
  rw [abs_le_lem_1736 hB hcu (c * θ), abs_le_lem_1736 hB hu θ, mul_smul, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, convex_measure_eq_lem_3270]

theorem convex_measure_prop_lem_1342 (c θ : ℝ≥0) (y : ConvexMeasureNs1988 w Γ) :
    MatrixLinearExpansionNs (card_prop_lem_8 (c * θ) (ConvexMeasureNs1988.smul c y)) (ConvexMeasureNs1988.smul c (card_prop_lem_8 θ y)) 0 := by
  intro X hX
  show dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 (c * θ) (c • y.Y X)) (c • core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X)) ≤ 0
  rw [convex_measure_eq_lem_5910 hX (y.fix X hX) θ c, dist_self]

end ArtinDedekindLSeries.Full.ConvexMeasureNs392.ConvexMeasureNs922
