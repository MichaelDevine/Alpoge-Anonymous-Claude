import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdeal

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prime_spectrum_ideal_norm_mem_of_sum_lem_4 (hr : InfPlaceGaloisIdealStruct) (σ : Gal(L/K)) (n : ℕ) :
    combinatorics_graph_prop_of_prime_sum_lem_2 hr σ n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k else 0 := by
  classical
  set S := (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset with hS
  have key : ∀ g : HeightOneSpectrum (𝓞 K) → ℕ → ℂ,
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0) =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then g v k else 0 := by
    intro g
    apply finsum_eq_sum_of_support_subset
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
    have matrix_linear_eq_lem_14132 : Ideal.absNorm v.asIdeal ^ k = n := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (by simp [h])
    have schemes_curves_mem_lem_272 : k ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      omega
    rw [hS, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← matrix_linear_eq_lem_14132]
    exact Nat.le_self_pow schemes_curves_mem_lem_272 _
  have e1 : ∀ ψ ∈ card_sum_dvd_lem K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (artinGaloisDef_146 hr ψ).primeSpectrumIdealNormIdealDef n =
      (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then
          (artinGaloisDef_146 hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
        else 0 := by
    intro ψ _
    congr 1
    have h := key (fun v k ↦
      (artinGaloisDef_146 hr ψ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
    beta_reduce at h
    exact h
  have e2 := key (fun v k ↦ (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * primeSpectrumIdealSumDef hr σ v k)
  beta_reduce at e2
  rw [e2]
  unfold combinatorics_graph_prop_of_prime_sum_lem_2
  rw [Finset.sum_congr rfl e1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · simp only [primeSpectrumIdealSumDef, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ ↦ by ring
  · simp

end

end ArtinGaloisNs2122
end Deduction
