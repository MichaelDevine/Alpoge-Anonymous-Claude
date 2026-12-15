import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionIdealCardEq
import Proofs.ArtinGalois.DeductionSumMem1088

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem sum_mem_lem_1010 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (n : ℕ) :
    (ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 L n : ℂ) = ∑ ψ ∈ card_sum_dvd_lem K L, (artinGaloisDef_146 hr ψ).primeSpectrumIdealNormIdealDef n := by
  classical
  have hT := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n
  have hsupp : ∀ {M : Type} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M),
      (∀ v k, 1 ≤ k → n < Ideal.absNorm v.asIdeal → f v k = 0) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ hT.toFinset := by
    intro M _ f hf v core_arithmetic_eq_lem_15176
    have hle : Ideal.absNorm v.asIdeal ≤ n := by
      by_contra hle
      exact core_arithmetic_eq_lem_15176 (Finset.sum_eq_zero fun k hk => hf v k (Finset.mem_Icc.1 hk).1 (not_le.1 hle))
    simpa using hle
  have deriv_coeff_nat_deg_le_lem_6 : ∀ (v : HeightOneSpectrum (𝓞 K)) (k : ℕ), 1 ≤ k → n < Ideal.absNorm v.asIdeal →
      Ideal.absNorm v.asIdeal ^ k ≠ n := fun v k hk h =>
    (lt_of_lt_of_le h (Nat.le_self_pow (by omega) _)).ne'
  rw [prime_spectrum_ideal_norm_mem_of_sum_lem (K := K) (L := L) n,
    finsum_eq_sum_of_support_subset _ (hsupp (fun v j =>
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)
      fun v k hk h => by simp [deriv_coeff_nat_deg_le_lem_6 v k hk h])]
  unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
  rw [Finset.sum_congr rfl fun ψ _ => finsum_eq_sum_of_support_subset _ (hsupp (fun v k =>
      if Ideal.absNorm v.asIdeal ^ k = n then
        (artinGaloisDef_146 hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
      fun v k hk h => by simp [deriv_coeff_nat_deg_le_lem_6 v k hk h])]
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [h, true_and, ↓reduceIte]
    rw [← Finset.sum_mul, ideal_ncard_mem_of_prime_spectrum_lem hr hab v (Finset.mem_Icc.1 hk).1]
    split_ifs <;> simp
  · simp [h]

end

end ArtinGaloisNs2122
end Deduction
