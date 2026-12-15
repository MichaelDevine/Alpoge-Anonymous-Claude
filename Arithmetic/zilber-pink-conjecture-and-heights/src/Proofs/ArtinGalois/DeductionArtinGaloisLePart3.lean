import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdeal

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

attribute [local instance] FractionRing.liftAlgebra

private lemma artin_galois_le_of_prime_spectrum_ideal_lem (v : HeightOneSpectrum (𝓞 K)) (core_arithmetic_eq_lem_15176 : v ∈ IsPrimeSpectrumIdealAbsNePred K L)
    (Q : Ideal (𝓞 L)) (h_eq_hyp_5318 : Q.IsMaximal) (hQ : Q.under (𝓞 K) = v.asIdeal) :
    2 ≤ Q.ramificationIdx (𝓞 K) := by
  have hI : Q.inertia Gal(L/K) ≠ ⊥ := core_arithmetic_eq_lem_15176 Q h_eq_hyp_5318 hQ
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  have h1 : 1 < Nat.card (Q.inertia Gal(L/K)) := (Subgroup.one_lt_card_iff_ne_bot _).mpr hI
  rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal Q,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal Q Gal(L/K)] at h1
  omega

omit [IsGalois K L] in
private lemma ideal_dvd_of_prime_spectrum_lem_6 (v : HeightOneSpectrum (𝓞 K)) (Q : Ideal (𝓞 L))
    (hQ : Q ∈ v.asIdeal.primesOver (𝓞 L)) :
    Q ^ (Q.ramificationIdx (𝓞 K) - 1) ∣ differentIdeal (𝓞 K) (𝓞 L) := by
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  have hdvd : Q ^ Q.ramificationIdx (𝓞 K) ∣ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) v.ne_bot]
    exact Finset.dvd_prod_of_mem _ (by simpa using hQ)
  exact pow_sub_one_dvd_differentIdeal (𝓞 K) Q _ v.ne_bot hdvd

theorem ideal_ne_lem_8 : (IsPrimeSpectrumIdealAbsNePred K L).Finite := by
  have hD : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hD' : (differentIdeal (𝓞 K) (𝓞 L)).under (𝓞 K) ≠ ⊥ := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    exact Ideal.under_ne_bot_of_integral_mem hx0 hx (Algebra.IsIntegral.isIntegral x)
  refine (Ideal.finite_factors hD').subset ?_
  intro v core_arithmetic_eq_lem_15176
  have det_exists_lem_30 : RingHom.ker (algebraMap (𝓞 K) (𝓞 L)) ≤ v.asIdeal := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 L))).mp
      (FaithfulSMul.algebraMap_injective _ _)]
    exact bot_le
  have hv' : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal det_exists_lem_30
  have h2 := artin_galois_le_of_prime_spectrum_ideal_lem v core_arithmetic_eq_lem_15176 Q h_eq_hyp_5318 hQ
  have hmem : Q ∈ v.asIdeal.primesOver (𝓞 L) := ⟨h_eq_hyp_5318.isPrime, ⟨hQ.symm⟩⟩
  have h := ideal_dvd_of_prime_spectrum_lem_6 v Q hmem
  have val_fld_6416 : Q ∣ differentIdeal (𝓞 K) (𝓞 L) := (dvd_pow_self Q (by omega)).trans h
  change v.asIdeal ∣ _
  rw [Ideal.dvd_iff_le] at val_fld_6416 ⊢
  rw [← hQ]
  exact Ideal.comap_mono val_fld_6416

theorem prod_mem_lem_186 :
    (∏ v ∈ (ideal_ne_lem_8 (K := K) (L := L)).toFinset, v.asIdeal).map
        (algebraMap (𝓞 K) (𝓞 L)) ∣ differentIdeal (𝓞 K) (𝓞 L) ^ 2 := by
  classical
  rw [show ∀ I : Ideal (𝓞 K), I.map (algebraMap (𝓞 K) (𝓞 L)) =
      Ideal.mapHom (algebraMap (𝓞 K) (𝓞 L)) I from fun _ => rfl, map_prod]
  simp only [Ideal.mapHom_apply]
  apply Finset.prod_dvd_of_coprime
  · intro v _ w _ hvw
    simp only [Function.onFun]
    rw [Ideal.isCoprime_iff_sup_eq, ← Ideal.map_sup,
      v.isMaximal.coprime_of_ne w.isMaximal (fun h => hvw (HeightOneSpectrum.ext h)), Ideal.map_top]
  · intro v core_arithmetic_eq_lem_15176
    rw [Set.Finite.mem_toFinset] at core_arithmetic_eq_lem_15176
    have hv' : v.asIdeal.IsMaximal := v.isMaximal
    rw [Ideal.map_algebraMap_eq_finsetProd_pow (R := 𝓞 L) v.ne_bot]
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hPQ
      simp only [Function.onFun]
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      have hQ' : Q ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hQ
      apply IsCoprime.pow
      rw [Ideal.isCoprime_iff_sup_eq]
      exact (Ideal.isMaximal_of_mem_primesOver hP').coprime_of_ne
        (Ideal.isMaximal_of_mem_primesOver hQ') hPQ
    · intro P hP
      have hP' : P ∈ v.asIdeal.primesOver (𝓞 L) := by simpa using hP
      have h_step_hyp_1450 : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP'
      have h2 := artin_galois_le_of_prime_spectrum_ideal_lem v core_arithmetic_eq_lem_15176 P h_step_hyp_1450 hP'.2.over.symm
      have h := ideal_dvd_of_prime_spectrum_lem_6 v P hP'
      calc P ^ P.ramificationIdx (𝓞 K) ∣ P ^ ((P.ramificationIdx (𝓞 K) - 1) * 2) :=
            pow_dvd_pow _ (by omega)
        _ = (P ^ (P.ramificationIdx (𝓞 K) - 1)) ^ 2 := pow_mul _ _ _
        _ ∣ _ := pow_dvd_pow_of_dvd h 2

end

end ArtinGaloisNs2122
end Deduction
