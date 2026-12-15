import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def primeSpectrumIdealNormIdealDef_2 (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def primeSpectrumIdealNormIdealDef_12 (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def discrAbsDef_2 (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def zetaLseriesDef (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (discrAbsDef_2 hFE K) 0

end SchemeSetting

end Deduction
