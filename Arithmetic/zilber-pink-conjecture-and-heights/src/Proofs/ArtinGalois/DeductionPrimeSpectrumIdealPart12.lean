import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart10

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def IsPrimeSpectrumIdealNormIdealLePred10 (σ : Gal(L/K)) (x : ℝ) : Set (HeightOneSpectrum (𝓞 L)) :=
  {Q | Q.asIdeal.inertia Gal(L/K) = ⊥ ∧ IsArithFrobAt (𝓞 K) σ Q.asIdeal ∧
    (Ideal.absNorm (Q.asIdeal.under (𝓞 K)) : ℝ) ≤ x}

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_40 (x : ℝ) :
    {v : HeightOneSpectrum (𝓞 K) | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite := by
  have hT : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊x⌋₊).preimage
      (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)
  refine hT.subset ?_
  intro v core_arithmetic_eq_lem_15176
  exact Nat.le_floor core_arithmetic_eq_lem_15176

omit [IsGalois K L] in
private lemma prime_spectrum_abs_eq_lem (v : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.asIdeal.under (𝓞 K) = v.asIdeal}.Finite := by
  have := v.isMaximal
  refine ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 L)).preimage
    (f := HeightOneSpectrum.asIdeal) (fun a _ b _ h => HeightOneSpectrum.ext_iff.mpr h)).subset ?_
  intro Q hQ
  exact ⟨Q.isPrime, ⟨hQ.symm⟩⟩

theorem artin_galois_eq_lem_6370 (σ : Gal(L/K)) (x : ℝ) : (IsPrimeSpectrumIdealNormIdealLePred10 σ x).Finite := by
  refine ((ideal_norm_ideal_le_of_prime_spectrum_lem_40 (K := K) x).biUnion fun v _ => prime_spectrum_abs_eq_lem (L := L) v).subset ?_
  intro Q hQ
  simp only [Set.mem_iUnion]
  exact ⟨HeightOneSpectrum.under (𝓞 K) Q, hQ.2.2, rfl⟩

theorem card_ncard_eq_lem (σ : Gal(L/K)) (x : ℝ) :
    (IsPrimeSpectrumIdealNormIdealLePred10 σ x).ncard * orderOf σ =
      Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) * IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x := by
  classical
  have hS := artin_galois_eq_lem_6370 σ x
  have hT : {v ∈ primeSpectrumGaloisDef σ | (Ideal.absNorm v.asIdeal : ℝ) ≤ x}.Finite :=
    (ideal_norm_ideal_le_of_prime_spectrum_lem_40 (K := K) x).subset fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.2
  have key : hS.toFinset.card = ∑ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card := by
    refine Finset.card_eq_sum_card_fiberwise ?_
    intro Q hQ
    rw [Set.Finite.coe_toFinset] at hQ
    rw [Set.Finite.coe_toFinset]
    exact ⟨⟨Q.asIdeal, Q.isMaximal, rfl, hQ.1, hQ.2.1⟩, hQ.2.2⟩
  have h_step_hyp_26934 : ∀ v ∈ hT.toFinset,
      (hS.toFinset.filter fun Q => HeightOneSpectrum.under (𝓞 K) Q = v).card * orderOf σ =
        Nat.card (Subgroup.centralizer ({σ} : Set Gal(L/K))) := by
    intro v core_arithmetic_eq_lem_15176
    rw [Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
    rw [← prime_spectrum_ideal_card_eq_lem σ v core_arithmetic_eq_lem_15176.1, ← Set.ncard_coe_finset]
    congr 2
    ext Q
    rw [Finset.coe_filter]
    constructor
    · rintro ⟨hQ, rfl⟩
      rw [Set.Finite.mem_toFinset] at hQ
      exact ⟨rfl, hQ.1, hQ.2.1⟩
    · rintro ⟨h0, h1, h2⟩
      have hv' : HeightOneSpectrum.under (𝓞 K) Q = v := HeightOneSpectrum.ext_iff.mpr h0
      subst hv'
      exact ⟨(Set.Finite.mem_toFinset hS).mpr ⟨h1, h2, core_arithmetic_eq_lem_15176.2⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card _ hS, key, Finset.sum_mul, Finset.sum_congr rfl h_step_hyp_26934,
    Finset.sum_const, smul_eq_mul, IsPrimeSpectrumGaloisIdealNormLePred, Set.ncard_eq_toFinset_card _ hT, mul_comm]

end

end ArtinGaloisNs2122
end Deduction
