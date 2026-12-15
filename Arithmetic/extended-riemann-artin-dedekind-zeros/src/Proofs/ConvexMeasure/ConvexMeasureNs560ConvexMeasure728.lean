module
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs546ZmodEqLin

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem convex_measure_prop_lem_728 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {u v : Node2} (huv : Node2.IsSubmoduleIffPred p u ≠ Node2.IsSubmoduleIffPred p v) {a : AbsAbsStruct r}
    (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : Node2) :
    FilteredRingGrading.WittSubspacePointsNs4 (IsConvexMeasureExistsPred2 S U lam ι r u) (IsConvexMeasureExistsPred2 S U lam ι r v) (IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w) := by
  have complex_analytic_eq_lem_858 := convex_measure_prop_lem_1558 S (ι := ι) (r := r) hW hUo hUI h_step_hyp_7150 huv
  rw [complex_analytic_eq_lem_858.polynomial_rings_iff_lem_330]
  have h1 := MatrixLinearNs546.matrix_linear_le_lem_132 S (ι := ι) hW hUo hUI h_step_hyp_7150 ha haU w u
  have h2 := MatrixLinearNs546.matrix_linear_le_lem_132 S (ι := ι) hW hUo hUI h_step_hyp_7150 ha haU w v
  have h3 := complex_analytic_eq_lem_858.convex_measure_iff_lem_230 (IsAbsZmodPropPred8 S 1 a (val_iff_lem_8 ι r) w)
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
