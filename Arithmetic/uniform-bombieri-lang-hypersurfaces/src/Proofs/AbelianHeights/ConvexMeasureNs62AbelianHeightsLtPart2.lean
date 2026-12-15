module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField

theorem abelian_heights_lt_of_prime_spectrum_lem_4 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    0 < primeSpectrumIdealPrimeSpectrumDef (F := ℚ) w := by
  exact Ideal.ramificationIdx_pos w.asIdeal (𝓞 ℚ)

end Corollaries.ConvexMeasureNs62
