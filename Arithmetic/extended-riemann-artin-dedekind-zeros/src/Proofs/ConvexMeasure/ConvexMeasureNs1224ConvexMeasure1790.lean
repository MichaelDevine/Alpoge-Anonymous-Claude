module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1224
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)

theorem convex_measure_prop_lem_1790 {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : ArtinDedekindLSeries.ConvexMeasureNs188.IsConvexMeasureEqZeroPred4 n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ matrix_linear_eq_lem_80 p) (l : Fin (r + 1)) : AnalyticZeroFree.ConvexMeasureNs1910 n (ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_830 c U l) := by
  have hg : ∀ μ, artinGaloisDef_1432 U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold artinGaloisDef_1432
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (artinGaloisDef_1432 U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_830, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_830, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [ArtinDedekindLSeries.ConvexMeasureNs188.convexMeasureDef_830, hc.2 l j hj]

theorem convex_measure_eq_lem_1254 (n : ℕ) : AnalyticZeroFree.Cone.mass_2 p n (fun _ _ => 0) = 0 := by
  simp [AnalyticZeroFree.Cone.mass_2, AnalyticZeroFree.core_arithmetic_prop_lem_2, primeIntegralPrimeDef_2]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1224
