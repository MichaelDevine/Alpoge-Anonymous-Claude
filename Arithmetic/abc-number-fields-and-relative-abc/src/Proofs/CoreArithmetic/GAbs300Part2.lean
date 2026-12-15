import Proofs.CoreArithmetic.GWeightsAbsLt466
import Proofs.ConvexMeasure.MatrixLinearNs1650CardProdLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.G
open PlacedTensorLiouville PlacedTensorLiouville.Heights
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureFramesNs (tendsto_log_abs_eq_lem tendsto_log_abs_eq_lem_6 exp_abs_eventually_of_tendsto_log_lem convex_measure_eq_zero_lem_470
  convex_measure_eq_lem_4292
  convex_measure_eq_lem_1566 convex_measure_eq_lem_6306)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def absDef_300 (R : ConvexMeasureNs2052) (τ : ι → ℝ≥0) : MatrixLinearNs1586 dep → ℕ → ℝ
  | (β, false) => fun i => τ (WittSubspaceNs122.core_arithmetic_mem_lem_6 β) * R.J i
  | (_, true) => R.logDef_22

variable {dep} {R : ConvexMeasureNs2052} {τ : ι → ℝ≥0} {Z : MatrixLinearNs1586 dep → convexMeasureDef_416} {y : ι → convexMeasureDef_58}

variable {a b c : ℕ → ℕ} (W : ConvexMeasureNs908 R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.ConvexMeasureNs52 Z (absDef_300 dep R τ))
  (hy : MatrixLinearNs106 R τ y)
include hn hd hτ h

end Arithmetic2.G
