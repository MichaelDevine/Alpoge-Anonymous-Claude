module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.CombinatoricsGraphNs150MainConvexMeasureBij
public import Proofs.ConvexMeasure.ConvexMeasureNs234ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem abs_le_of_log_lem_2 : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (IsMatrixLinearNePred4 : ℝ),
      (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) →
      (κ : ℝ) * (m + 1) * (1 + Real.log IsMatrixLinearNePred4) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], ConvexMeasureNs1216 ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * IsMatrixLinearNePred4 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.ConvexMeasureNs1206 sc (Q i) (Cone.IsPrimeZmodLtPred4 n' (𝒥.indicator 1))) (v : Node2),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (convexMeasureDef_326 (𝓔 := 𝓔) (N := N) b) (convexMeasureDef_134 (κ := κ) J v) (convexMeasureDef_10 m v (convexMeasureDef_790 𝓔 N)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  exact ConvexMeasureMainNs.abs_le_of_log_lem_4

theorem convex_measure_le_of_log_inj_lem : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      Le (zmodDef_64 (𝓔 := 𝓔) (N₁ := N₁)) (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) (ConvexMeasureNs1988.coreArithmeticDef_2316 (5 * m : ℝ≥0))
        (ConvexMeasureNs1482.tendstoDef sc 6) := by
  exact ConvexMeasureNs234.convex_measure_le_of_log_inj_lem_2

end ArtinDedekindLSeries.Filter
