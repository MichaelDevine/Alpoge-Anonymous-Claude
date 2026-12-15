module

public import Proofs.ConvexMeasure.HeightsConvexMeasureLog
public import Proofs.ConvexMeasure.ConvexMeasureNs1276TendstoLogEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1276
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : CoreArithmeticNs226} {u v w : ℕ → ℕ}

theorem abs_eventually_lem_52 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.sumDef_10 i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [h_step_hyp_14842.1] with i hu
  cases 𝔭 with
  | fin u => simp [CoreArithmeticNs226.sumDef_10, CoreArithmeticNs226.u]
  | inf u => simpa [CoreArithmeticNs226.sumDef_10] using one_le_two.trans hu

variable (W : ConvexMeasureNs908 R a b c)

end PlacedTensorLiouville.Heights.ConvexMeasureNs1276
