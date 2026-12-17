import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceIdeal13

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def aux_sym_461 (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def aux_sym_8698 (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def numberFieldComplexDef_4 (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  aux_sym_193.aux_sym_7919 hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def numberFieldComplexDef (hFE : numberFieldComplexDerivDef) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (numberFieldComplexDef_4 hFE K) 0

end aux_sym_956

end AuxNs288
