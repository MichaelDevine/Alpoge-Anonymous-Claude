module
public import Proofs.Measure.MeasureCoprimeTendstoDefs2
public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Topology.FrequentlyFilterFinset2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs4012
open AuxNs6363
variable {R : AuxNs6363}

theorem tendsto_nhds_lem_202 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (R.aux_sym_5952.mono_left R.hU)

theorem tendsto_nhds_lem_276 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_nhds_lem_202 (R := R)).const_mul k |>.const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' (((R.aux_sym_5952.mono_left R.hU).eventually_gt_atTop 0).mono fun i hi => ?_)
  field_simp

end aux_sym_4249.AuxNs1028.AuxNs4012
