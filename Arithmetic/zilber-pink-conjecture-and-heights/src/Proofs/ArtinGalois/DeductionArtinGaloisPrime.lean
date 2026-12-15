import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.ArtinGalois.DeductionArtinGalois146

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem artin_galois_prop_of_prime_spectrum_lem_8 (hr : InfPlaceGaloisIdealStruct) (v : HeightOneSpectrum (𝓞 K)) :
    (artinGaloisDef_146 (K := K) (L := L) hr 1).toFun v.asIdeal = 1 := by
  classical
  have core_arithmetic_eq_lem_15176 : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have h := (hr K L 1).choose_spec.1 Q σ hσ
  have hu : Q.under (𝓞 K) = v.asIdeal := (Ideal.LiesOver.over (P := Q) (p := v.asIdeal)).symm
  rw [hu] at h
  unfold artinGaloisDef_146
  rw [h]
  simp

theorem artin_galois_prop_lem_792 (hr : InfPlaceGaloisIdealStruct) (n : ℕ) :
    (artinGaloisDef_146 (K := K) (L := L) hr 1).primeSpectrumIdealNormIdealDef n = (ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n : ℂ) := by
  unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6
  have hc := Complex.ofRealHom.toAddMonoidHom.map_finsum_of_injective Complex.ofReal_injective
    (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, Complex.ofRealHom_eq_coe] at hc
  rw [hc]
  refine finsum_congr fun v => ?_
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [artin_galois_prop_of_prime_spectrum_lem_8 (L := L) hr v, one_pow, one_mul]
  split_ifs <;> simp

theorem artin_galois_prop_lem_830 (hr : InfPlaceGaloisIdealStruct) {s : ℂ} (hs : 1 < s.re) :
    (artinGaloisDef_146 (K := K) (L := L) hr 1).lseriesCoeffDef s = dedekindZeta K s := by
  rw [ZetaLSeriesNs6.lseries_log_eq_lem_2 _ hs, ZetaLSeriesNs2.dedekind_zeta_lseries_log_eq_lem hs]
  congr 2
  funext n
  rw [artin_galois_prop_lem_792 (L := L) hr n]

end

end ArtinGaloisNs2122
end Deduction
