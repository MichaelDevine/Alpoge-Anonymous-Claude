module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ArtinDedekindLSeries

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SchemesCurvesNs564

variable (E : SchemesCurvesNs564 L)

def CoreArithmeticNs30 (f : ArtinGaloisNs950 L) : ℝ :=
  ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
    ∑ k ∈ (Finset.Icc 1 E.CoreArithmeticNs2718).filter (fun k => j + k * E.m₁ < E.CoreArithmeticNs2718),
      E.artinGaloisDef_610 * E.expDef_24 j * (f (E.MatrixLinearNs718 ^ k * τ) j : ℝ) * f τ (j + k * E.m₁)

end SchemesCurvesNs564

end ArtinDedekindLSeries
