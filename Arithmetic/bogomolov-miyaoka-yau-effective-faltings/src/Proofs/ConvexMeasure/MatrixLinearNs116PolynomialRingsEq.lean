import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasure1214

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

open PolynomialRingsNs560 in
theorem polynomial_rings_eq_lem_3610 : IsPolynomialRingsEqPred974 := fun IsSchemesCurvesNeZeroPred10 sh _ _ _ _ hU =>
  ⟨polynomial_rings_ne_zero_lem_110 IsSchemesCurvesNeZeroPred10 hU, fun _ ha => ⟨polynomial_rings_eq_lem_936 sh hU ha, polynomial_rings_eq_lem_864 sh hU ha, fun _ => convex_measure_prop_lem_1214 sh hU ha,
    fun _ => convex_measure_prop_lem_1424 sh hU ha, fun _ => convex_measure_prop_lem_320 sh hU ha, convex_measure_eq_lem_2426, convex_measure_eq_lem_3450⟩⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116
