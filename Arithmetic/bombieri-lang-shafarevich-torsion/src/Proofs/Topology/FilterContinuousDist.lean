import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.Measure.MeasurableMeasureIntegral23
set_option autoImplicit false

open Metric Filter Topology aux_sym_5167.AuxNs5459

namespace aux_sym_7646

theorem aux_lem_30620 : aux_decl_844 → AuxNs3220 → expDef_46 → integralMvpolyComplexDef_2 := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ aux_sym_6612 hK h_step_1397 aux_sym_6589 => MeasurableMeasureNs81.aux_sym_216 aux_sym_6612 hK h_step_1397 aux_sym_6589 fun G aux_sym_4746 hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (aux_sym_4746 y).ne'
  have wt : AuxNs4801 (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.aux_sym_10536 p _ _ isOpen_ball wt).1 fun y hy ψ hψ aux_sym_4537 v => ?_).2 w₀ u
    fun ζ hζ => MeasurableMeasureNs81.aux_decl_730 w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) aux_sym_4537 ?_
  simp only [Real.exp_log (aux_sym_4746 _)]
  exact (hG y hy).2 v

end aux_sym_7646
