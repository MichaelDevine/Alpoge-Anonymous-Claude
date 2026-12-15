module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def MatrixLinearNs708 (E : SchemesCurvesNs564 L) (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ m ≤ E.sc.n ∧ ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ E.CoreArithmeticNs114 m r₁ F ∧ E.CoreArithmeticNs114 m r₂ F' ∧
    E.IsArtinGaloisNeZeroPred16 (F r₁) (F' r₂)

def WittSubspaceNs360 (E : SchemesCurvesNs564 L) (m r₁ r₂ : ℕ) {ι : Type} (t : ι → ℕ × ℕ) (q : ι → ℕ) : Prop :=
  (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) ∧ (∀ z, E.SchemesCurvesNs40 m (r₁ + r₂) (q z)) ∧ ∀ z, ConvexMeasureNs1540 E.w E.sc m (q z)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
