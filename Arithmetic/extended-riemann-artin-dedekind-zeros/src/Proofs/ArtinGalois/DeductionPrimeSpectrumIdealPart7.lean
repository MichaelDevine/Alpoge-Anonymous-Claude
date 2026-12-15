import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionArtinGaloisNotPart2
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs4

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

open scoped Classical in
theorem prime_spectrum_ideal_norm_mem_of_sum_lem_2 (hm : m ≠ ⊥) [Finite (IdealCoprimeStruct K M m)] (n : ℕ) :
    ∑ᶠ χ : IdealCoprimeStruct K M m →* ℂˣ, (artinGaloisDef_1524 hm χ).primeSpectrumIdealNormIdealDef n =
      ∑ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ IsCoprime v.asIdeal m ∧
            IsIdealCoprimeIdealExistsPred K M m (v.asIdeal ^ k) ⊤ then
          (Nat.card (IdealCoprimeStruct K M m) : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  have : IsCancelMul (IdealCoprimeStruct K M m) := artin_galois_eq_lem_6314 K M m
  have : Finite (IdealCoprimeStruct K M m →* ℂˣ) := core_arithmetic_eq_lem_21582
  let : Fintype (IdealCoprimeStruct K M m →* ℂˣ) := Fintype.ofFinite _
  have hfin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) |
      Ideal.absNorm v.asIdeal ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).preimage
      (fun a _ b _ h => IsDedekindDomain.HeightOneSpectrum.ext h)
  set S := hfin.toFinset with hS
  have hsupp : ∀ (f : IsDedekindDomain.HeightOneSpectrum (𝓞 K) → ℕ → ℂ),
      (∀ v k, f v k ≠ 0 → Ideal.absNorm v.asIdeal ^ k = n) →
      (Function.support fun v => ∑ k ∈ Finset.Icc 1 n, f v k) ⊆ (S : Set _) := by
    intro f hf v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
    have schemes_curves_mem_lem_272 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have heq := hf v k coeff_ne_zero_of_val_lem
    rw [hS, Set.Finite.coe_toFinset]
    show Ideal.absNorm v.asIdeal ≤ n
    rw [← heq]
    exact Nat.le_self_pow (by omega) _
  have hL : ∀ χ : IdealCoprimeStruct K M m →* ℂˣ, (artinGaloisDef_1524 hm χ).primeSpectrumIdealNormIdealDef n =
      ∑ v ∈ S, ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (artinGaloisDef_1524 hm χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)
          else 0 := by
    intro χ
    unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
    exact finsum_eq_sum_of_support_subset _
      (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))
  rw [finsum_eq_sum_of_support_subset _
    (hsupp _ (fun v k h => by by_contra h'; exact h (by simp [h'])))]
  rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_congr rfl (fun χ _ => hL χ)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have schemes_curves_mem_lem_272 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have h_step_hyp_7524 := ideal_coprime_eq_of_prime_spectrum_sum_lem (M := M) hm v k schemes_curves_mem_lem_272
  rw [finsum_eq_sum_of_fintype] at h_step_hyp_7524
  by_cases hA : Ideal.absNorm v.asIdeal ^ k = n
  · simp only [hA, ↓reduceIte, true_and]
    rw [← Finset.sum_mul, h_step_hyp_7524]
    split_ifs <;> simp
  · simp [hA]

end WittSubspaceNs4

end ArtinGaloisNs1706

end Deduction
