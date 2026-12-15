module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraph596
public import Proofs.ZetaLSeries.ArtinDedekindLSeriesZetaLseriesLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesInfPlaceGalois
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart3
public import Proofs.ZetaLSeries.AnalyticZeroFreeRightHalfZero

@[expose] public section

namespace ArtinDedekindLSeries

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def coreArithmeticDef_2070 {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def IsSumLePred22 {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, IsSumLePred104 θ → 0 ≤ (∑ g, θ g * χ g).re

end

end ArtinDedekindLSeries
