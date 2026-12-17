module

public import Proofs.Measure.MeasureCoprimeTendstoDefs
public import Proofs.Measure.MeasurePrimeCoprime2
public import Proofs.Topology.FrequentlyFilterFinset

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs4012
open AuxNs6363
variable {R : AuxNs6363}

theorem tendsto_nhds_lem_202 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_lem_9

theorem tendsto_nhds_lem_276 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_nhds_lem_202 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [AuxNs594.eventually_filter_lt_lem_3] with i aux_sym_5952
  field_simp

variable {A B : auxDef_6683} {x y : ℕ → ℝ}

end aux_sym_4249.AuxNs1028.AuxNs4012
