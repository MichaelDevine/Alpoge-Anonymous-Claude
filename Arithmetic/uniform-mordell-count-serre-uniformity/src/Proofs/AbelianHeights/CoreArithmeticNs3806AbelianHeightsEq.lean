module
public import Proofs.ArtinGalois.CoreArithmeticNs3806PrimeSpectrumPrime

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806

open IsDedekindDomain NumberField

namespace AbelianHeightsNs330

variable {F : Type} [Field F] [NumberField F]

theorem abelian_heights_eq_of_prime_spectrum_lem_6 (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    Corollaries.valPrimeSpectrumDef_6 v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold Corollaries.valPrimeSpectrumDef_6
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem ideal_prop_of_prime_spectrum_prime_lem (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (core_arithmetic_eq_lem_15176 : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using core_arithmetic_eq_lem_15176)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end AbelianHeightsNs330

open AbelianHeightsNs330 in
theorem abelian_heights_eq_lem_1020 : AbelianHeightsNs330 := by
  intro F _ _ v p hp core_arithmetic_eq_lem_15176
  have h_ideal_hyp_142 := ideal_prop_of_prime_spectrum_prime_lem v hp core_arithmetic_eq_lem_15176
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_mem_hyp_2074 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have mvpoly_poly_coeff_eq_lem_106 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have h_step_hyp_43114 : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [h_step_hyp_43114, abelian_heights_eq_of_prime_spectrum_lem_6 v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ h_mem_hyp_2074,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [mvpoly_poly_coeff_eq_lem_106]; simpa [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    mvpoly_poly_coeff_eq_lem_106, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806
