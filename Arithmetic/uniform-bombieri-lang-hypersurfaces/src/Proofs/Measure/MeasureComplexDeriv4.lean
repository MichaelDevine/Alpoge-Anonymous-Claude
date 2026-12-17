import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureComplexDerivMem
import Proofs.Measure.MeasureIntegrableIntegralMem2
import Proofs.Measure.MeasurableMeasureIntegralLe
import Proofs.Measure.MeasureComplexDerivLe3

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459

open AuxNs3344.AuxNs2591 in
private theorem complex_of_deriv_lem_2 {n : ℕ} {Ω : Set (AuxStruct22 n)} (h_step_54887 : IsOpen Ω)
    {f : AuxStruct22 n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, h_step_15249⟩ := nhds_basis_closedBall.mem_iff.1 (h_step_54887.mem_nhds hy)
  have hd := hf.mono h_step_15249
  exact MeasureIntegrableNs36.complex_dist_of_continuous_lem hR hd.continuousOn
    (fun z hz => MeasureComplexNs11.complex_prod_eq_of_deriv_lem hR hd hz) y (mem_ball_self hR)

open AuxNs3344.AuxNs2591 in
theorem aux_lem_5937 : AuxNs2591 := by
  intro n Ω h_step_54887
  refine ⟨fun h hh => ⟨complex_of_deriv_lem_2 h_step_54887 hh, fun y s hs hsub =>
    MeasurableMeasureNs114.measure_integral_le_of_complex_lem hs (hh.mono hsub)⟩,
    fun h hb => AuxNs443.complex_deriv_exists_of_eventually_lem h_step_54887 h hb⟩

end aux_sym_5167.AuxNs5459
