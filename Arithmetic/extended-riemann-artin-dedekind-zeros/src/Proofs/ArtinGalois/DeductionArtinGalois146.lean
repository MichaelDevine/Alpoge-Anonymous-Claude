import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def artinGaloisDef_146 (hr : InfPlaceGaloisIdealStruct) (ψ : Gal(L/K) →* ℂˣ) : ZetaLSeriesNs6 K :=
  (hr K L ψ).choose

variable (K L) in
def card_sum_dvd_lem : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def combinatorics_graph_prop_of_prime_sum_lem_2 (hr : InfPlaceGaloisIdealStruct) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ card_sum_dvd_lem K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (artinGaloisDef_146 hr ψ).primeSpectrumIdealNormIdealDef n

open scoped Classical in
def IsPrimeSpectrumIdealNormIdealExistsPred22 (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def idealNormIdealNcardDef (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ primeSpectrumGaloisDef σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end ArtinGaloisNs2122
end Deduction
