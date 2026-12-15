import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def primeSpectrumIdealSumDef (hr : InfPlaceGaloisIdealStruct) (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) : ℂ :=
  ∑ ψ ∈ card_sum_dvd_lem K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (artinGaloisDef_146 hr ψ).toFun v.asIdeal ^ k

variable (K L) in
def IsPrimeSpectrumIdealAbsNePred : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥}

end

end ArtinGaloisNs2122
end Deduction
