module

public import Proofs.ArtinGalois.QuantitativeArtinGalois706

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L)

def ArtinGaloisNs408 {σ : Type} [Fintype σ] [DecidableEq σ] {sc : CoreArithmeticNs3364} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α)) (R D ε : ℝ) : Prop :=
  ∀ X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α), MatrixLinearNs1134 (fun o α => X α o) →
    w.ConvexMeasureNs14 (w.artinGaloisDef_958 J X) R D (ε * Real.sqrt (Fintype.card σ))

end ArtinDedekindLSeries
