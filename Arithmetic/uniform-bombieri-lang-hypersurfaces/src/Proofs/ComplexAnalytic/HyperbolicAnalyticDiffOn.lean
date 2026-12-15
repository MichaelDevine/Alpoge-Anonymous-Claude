import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs1446ConvexMeasureMem
import Proofs.ConvexMeasure.ConvexMeasureNs1544ConvexMeasureMem
import Proofs.ConvexMeasure.ConvexMeasureNs1998NormIntegralLe
import Proofs.ConvexMeasure.ConvexMeasureNs100DerivNormLe

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic

open ConvexMeasureNs1032.ConvexMeasureNs814 in
private theorem analytic_prop_of_diff_on_diff_lem {n : ℕ} {Ω : Set (Space2 n)} (h_step_hyp_61992 : IsOpen Ω)
    {f : Space2 n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, h_step_hyp_17280⟩ := nhds_basis_closedBall.mem_iff.1 (h_step_hyp_61992.mem_nhds hy)
  have hd := hf.mono h_step_hyp_17280
  exact ConvexMeasureNs1544.analytic_prop_of_cont_prod_lem hR hd.continuousOn
    (fun z hz => ConvexMeasureNs1446.prod_eq_of_diff_on_diff_lem hR hd hz) y (mem_ball_self hR)

open ConvexMeasureNs1032.ConvexMeasureNs814 in
theorem complex_analytic_eq_lem_178 : ConvexMeasureNs814 := by
  intro n Ω h_step_hyp_61992
  refine ⟨fun h hh => ⟨analytic_prop_of_diff_on_diff_lem h_step_hyp_61992 hh, fun y s hs hsub =>
    ConvexMeasureNs1998.norm_integral_le_of_diff_on_diff_lem_8 hs (hh.mono hsub)⟩,
    fun h hb => ConvexMeasureNs100.diff_on_diff_tendsto_exists_lem_2 h_step_hyp_61992 h hb⟩

end Arithmetic2.Hyperbolic
