module

public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

abbrev MatrixLinearNs1586 (κ m : ℕ) : Type := Fin κ × Fin (m + 1)

abbrev MatrixLinearNs2330 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) : Type := ↥𝓔 × (MatrixLinearNs1586 κ m → ZMod N)

def convexMeasureDef_790 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) : MatrixLinearNs2330 𝓔 N → MatrixLinearNs1586 κ m → ℤ :=
  fun x α => (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ)

def MatrixLinearNs2814 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N) :=
  convexMeasureDef_876 ϖ R fun v => convexMeasureDef_10 m v (convexMeasureDef_790 𝓔 N)

def matrix_linear_le_lem_562 {κ m : ℕ} (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (N : ℕ) [NeZero N] (ϖ : ℝ≥0) (R : ℕ) : ConvexMeasureNs1988 w (MatrixLinearNs2330 𝓔 N) :=
  PolynomialRingsNs52.card_prop_lem_8 (5 * m) (MatrixLinearNs2814 (w := w) 𝓔 N ϖ R)

def IsSumZmodLePred (g : CoreArithmeticNs2422) {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  ∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420),
    if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (g.absDef_114 i).indicator 1 μ else 0

def zmodDef_64 {κ m : ℕ} {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)} {N N₁ : ℕ} (x : MatrixLinearNs2330 𝓔 N) (D : MatrixLinearNs1586 κ m → ZMod N₁) :
    MatrixLinearNs2330 𝓔 N :=
  (x.1, IsZmodZmodEqPred20 x.2 D)

end ArtinDedekindLSeries.Filter
