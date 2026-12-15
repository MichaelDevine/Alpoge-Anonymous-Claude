module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodLogZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

variable {Pl h_step_hyp_49496 σ : Type} (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N Q : σ → ℕ}

def IsConvexMeasureLePred126 (u : ℤ) (z : Box N) (π : Pl) : Bool :=
  decide (((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) < 0 ∨
    (N (e.up π) : ℤ) ≤ ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ))

def IsConvexMeasureLePred116 (b : Box Q) (z : Box N) (π : Pl) : Bool :=
  decide (Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val)

def zmodDef_80 (u : ℤ) (b : Box Q) (z : Box N) : Box Q :=
  fun α => e.wittSubspaceDef_454 u (IsZmodZmodEqPred20 b z) α - (((e.wittSubspaceDef_454 u z α).val : ℕ) : ZMod (Q α))

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
