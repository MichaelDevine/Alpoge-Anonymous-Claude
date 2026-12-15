module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ConvexMeasure.ConePrimeZmodLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def slice (D : ℕ) (Θ : ℝ) (a : ℕ → ℝ → ℝ≥0) (α : ℕ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  min 1 (Real.toNNReal ((D : ℝ) * a j μ / Θ - α))

open Classical in
def IsExpCardLePred (s : ℕ → ℝ → ℝ≥0) (h η : ℝ) (m : ℕ) : ℤ → ℕ := fun k' =>
  ((Finset.range m).filter fun j =>
    ∀ μ : ℝ, h * Real.exp (k' * η) < μ → μ ≤ h * Real.exp ((k' + 1) * η) → s j μ = 1).card

def expSumIntegralDef (s : ℕ → ℝ → ℝ≥0) (h β₀ : ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, ∫ μ in Set.Ioc h (h * Real.exp β₀), (s j μ : ℝ) / h

end ArtinDedekindLSeries.ArtinGaloisNs38
