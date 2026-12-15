module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

def primeZmodDef (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : AbsAbsStruct r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in matrix_linear_eq_lem_80 p, ∑ i : Fin (r + 1), ((AnalyticZeroFree.Cone.zmodZmodDef_270 N ω j μ : ℝ) * rho r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂zmodDef_38 p

def convexMeasureDef_104 (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : AbsAbsStruct r :=
  fun i => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • artinGaloisDef_1432 U)

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
