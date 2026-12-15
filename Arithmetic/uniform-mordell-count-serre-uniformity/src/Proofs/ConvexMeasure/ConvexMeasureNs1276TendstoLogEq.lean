module

public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1276
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052}

theorem tendsto_log_eq_lem_26 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_abs_eventually_lem_2

theorem tendsto_log_eq_lem_34 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_log_eq_lem_26 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [ConvexMeasureIndexNs.exp_eventually_lem_2] with i matrix_eq_zero_lem_168
  field_simp

variable {A B : convexMeasureDef_416} {x y : ℕ → ℝ}

end PlacedTensorLiouville.Heights.ConvexMeasureNs1276
