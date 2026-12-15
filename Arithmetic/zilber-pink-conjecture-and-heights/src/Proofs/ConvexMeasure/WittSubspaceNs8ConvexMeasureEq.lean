module
public import Proofs.ConvexMeasure.WittSubspaceNs8Depth

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open MeasureTheory Set
open scoped ENNReal

theorem convex_measure_eq_of_measurable_lem_54 {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (convex_measure_le_lem_3638 hm μ).measurable

end AnalyticZeroFree.WittSubspaceNs8
