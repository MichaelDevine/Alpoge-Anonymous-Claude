import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionFinPlaceAbsPart2

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma fin_place_abs_sum_exists_lem (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN
  refine (Ideal.finite_factors h0).subset ?_
  intro v core_arithmetic_eq_lem_15176
  exact Ideal.dvd_span_singleton.mpr core_arithmetic_eq_lem_15176

private lemma ideal_norm_ideal_ne_of_fin_place_lem (v : HeightOneSpectrum (𝓞 K)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  omega

private lemma ideal_norm_ideal_lt_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    ‖((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)‖ < 1 := by
  have h1 := ideal_norm_ideal_ne_of_fin_place_lem v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast h1
  · rw [Complex.neg_re]; linarith

private lemma ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 0 < s.re) :
    1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h' : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have := ideal_norm_ideal_lt_of_prime_spectrum_lem v hs
  rw [h', norm_one] at this
  exact lt_irrefl _ this

private lemma prod_mem_lem_258 (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    primeSpectrumIdealNormIdealDef_12 N K s = ∏ v ∈ (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset,
      (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  unfold primeSpectrumIdealNormIdealDef_12
  rw [finprod_eq_prod_of_mulSupport_subset (s := (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset)]
  · apply Finset.prod_congr rfl
    intro v core_arithmetic_eq_lem_15176
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using core_arithmetic_eq_lem_15176
    simp only [hv', ↓reduceIte]
  · intro v core_arithmetic_eq_lem_15176
    simp only [Function.mem_mulSupport] at core_arithmetic_eq_lem_15176
    have core_arithmetic_eq_lem_15176 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset]
    exact core_arithmetic_eq_lem_15176

open scoped Classical in
private lemma prime_spectrum_ideal_norm_ideal_mem_lem (N : ℕ) (hN : N ≠ 0) (s : ℂ) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0) =
      ∑ v ∈ (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset,
        -Complex.log (1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
  rw [finsum_eq_sum_of_support_subset (s := (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset)]
  · apply Finset.sum_congr rfl
    intro v core_arithmetic_eq_lem_15176
    have hv' : (N : 𝓞 K) ∈ v.asIdeal := by simpa using core_arithmetic_eq_lem_15176
    simp only [hv', ↓reduceIte]
  · intro v core_arithmetic_eq_lem_15176
    simp only [Function.mem_support] at core_arithmetic_eq_lem_15176
    have core_arithmetic_eq_lem_15176 : (N : 𝓞 K) ∈ v.asIdeal := by
      by_contra h'
      simp [h'] at core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset]
    exact core_arithmetic_eq_lem_15176

theorem lseries_log_eq_lem_4 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    primeSpectrumIdealNormIdealDef_12 N K s =
      exp (-LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ)) s) := by
  classical
  rw [prime_spectrum_ideal_norm_mem_of_lseries_log_lem hN hs, prime_spectrum_ideal_norm_ideal_mem_lem N hN s, prod_mem_lem_258 N hN s,
    Finset.sum_neg_distrib, neg_neg, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro v _
  rw [Complex.exp_log (ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_2 v hs)]

theorem diff_prod_mem_lem_16 {N : ℕ} (hN : N ≠ 0) : Differentiable ℂ (primeSpectrumIdealNormIdealDef_12 N K) := by
  have h : primeSpectrumIdealNormIdealDef_12 N K = ∏ v ∈ (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset,
      (fun s : ℂ ↦ 1 - ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (-s)) := by
    funext s
    rw [Finset.prod_apply, prod_mem_lem_258 N hN s]
  rw [h]
  apply Differentiable.finsetProd
  intro v _
  have coeff_ne_zero_of_val_lem : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
    have := ideal_norm_ideal_ne_of_fin_place_lem v
    exact_mod_cast (by omega : Ideal.absNorm v.asIdeal ≠ 0)
  exact (differentiable_const 1).sub (differentiable_id.neg.const_cpow (Or.inl coeff_ne_zero_of_val_lem))

theorem zeta_lseries_ne_zero_lem_2 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) : primeSpectrumIdealNormIdealDef_12 N K s ≠ 0 := by
  rw [lseries_log_eq_lem_4 hN hs]
  exact Complex.exp_ne_zero _

end SchemeSetting

end Deduction
