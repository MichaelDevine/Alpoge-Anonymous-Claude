module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.FilterMatrixLinearNs1586

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1862

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

def IsExpEqPred (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : Set ℝ := ⋃ i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420), g.absDef_114 i

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

def convexMeasureDef_418 {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)]
    (IsAnalyticDetDerivLePred : ∀ i, w.ConvexMeasureNs1206 sc (Q' i) (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1))) (ϖ : ℝ≥0) (R' : ℕ) :
    ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q') :=
  PolynomialRingsNs52.card_prop_lem_8 (5 * m) (convexMeasureDef_876 ϖ R' (convexMeasureDef_134 (κ := κ) IsAnalyticDetDerivLePred))

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1862
