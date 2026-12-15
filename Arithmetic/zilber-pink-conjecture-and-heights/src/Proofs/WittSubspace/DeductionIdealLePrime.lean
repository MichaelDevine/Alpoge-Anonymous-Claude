import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionIdealNormIdeal

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K : Type*} [Field K] [NumberField K]

theorem ideal_le_of_prime_spectrum_lem_6 {S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    S.primeIdealZetaSum s ≤ T.primeIdealZetaSum s := by
  have hf := Deduction.ArtinGaloisNs1706.WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_eq_lem_10 K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator S) (hf.indicator T)
  exact Set.indicator_le_indicator_of_subset h h0 v

theorem ideal_le_of_prime_spectrum_lem_2 (S T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    (S ∪ T).primeIdealZetaSum s ≤ S.primeIdealZetaSum s + T.primeIdealZetaSum s := by
  have hf := Deduction.ArtinGaloisNs1706.WittSubspaceNs4.prime_spectrum_ideal_norm_ideal_eq_lem_10 K hs
  have h0 : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := fun v => Real.rpow_nonneg (Nat.cast_nonneg _) _
  simp only [NumberField.Set.primeIdealZetaSum]
  rw [tsum_subtype (S ∪ T) (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)), tsum_subtype S (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    tsum_subtype T (fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)),
    ← Summable.tsum_add (hf.indicator S) (hf.indicator T)]
  refine Summable.tsum_le_tsum (fun v => ?_) (hf.indicator (S ∪ T))
    ((hf.indicator S).add (hf.indicator T))
  have core_arithmetic_eq_lem_15176 := h0 v
  by_cases hS : v ∈ S <;> by_cases hT : v ∈ T <;>
    simp [Set.indicator_apply, hS, hT, core_arithmetic_eq_lem_15176]

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
