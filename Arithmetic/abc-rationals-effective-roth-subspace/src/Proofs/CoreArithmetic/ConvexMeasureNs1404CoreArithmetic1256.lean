import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
import Proofs.ConvexMeasure.ConvexMeasureNs1404ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1404ConvexMeasureLePart2

section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
open PlacedTensorLiouville

theorem core_arithmetic_prop_lem_1256 {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {C : ℝ} (hP : (3 + 4 * √IsAbsIntegralLePred) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.IsLogLePred30 C :=
  ⟨by linarith, convex_measure_eq_lem_5370 d hP, convex_measure_eq_lem_4186 d (by linarith), convex_measure_eq_lem_7420 d (by linarith),
    convex_measure_eq_lem_5334 d (by linarith), convex_measure_eq_lem_1346 d (by linarith), convex_measure_eq_lem_6562 d
                              (by linarith),
    convex_measure_eq_lem_2298 d hC, convex_measure_eq_lem_2686 d (by linarith), convex_measure_eq_lem_2712 d (by linarith)⟩

end ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
