module
public import Proofs.ConvexMeasure.HeightsConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1276TendstoLogEqPart2

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs1276
open ConvexMeasureNs2052
variable {R : ConvexMeasureNs2052} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : CoreArithmeticNs226} {u v w : ℕ → ℕ}

theorem abs_eventually_lem_52 (h_step_hyp_14842 : 𝔭.ConvexMeasureSitesNs2 R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.sumDef_10 i : ℝ) ≤ 𝔭.u i := by
  refine h_step_hyp_14842.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [CoreArithmeticNs226.sumDef_10, CoreArithmeticNs226.u, IsAbelianHeightsLePred24]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [CoreArithmeticNs226.sumDef_10, CoreArithmeticNs226.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : ConvexMeasureNs908 R a b c)

end PlacedTensorLiouville.Heights.ConvexMeasureNs1276
