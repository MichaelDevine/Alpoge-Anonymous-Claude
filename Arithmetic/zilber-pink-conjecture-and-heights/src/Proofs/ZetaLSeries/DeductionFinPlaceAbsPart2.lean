import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionLseriesSumSum

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {K : Type*} [Field K] [NumberField K]

private lemma fin_place_abs_sum_exists_lem (N : ℕ) (hN : N ≠ 0) :
    {v : HeightOneSpectrum (𝓞 K) | (N : 𝓞 K) ∈ v.asIdeal}.Finite := by
  have h0 : (N : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI : Ideal.span {(N : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h0
  exact (Ideal.finite_factors hI).subset fun v core_arithmetic_eq_lem_15176 => Ideal.dvd_span_singleton.mpr core_arithmetic_eq_lem_15176

private lemma ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  omega

private lemma coeff_eq_of_mvpoly_poly_lem_10 (N : ℕ) (hN : N ≠ 0) (n : ℕ) :
    (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ) =
      ∑ v ∈ (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset, ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  classical
  have hB := fin_place_abs_sum_exists_lem (K := K) N hN
  unfold primeSpectrumIdealNormIdealDef_2
  rw [finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    have h_card_hyp_180 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp core_arithmetic_eq_lem_15176
    rw [Complex.ofReal_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have schemes_curves_mem_lem_272 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · rw [ite_eq_left ⟨h_card_hyp_180, h⟩, ite_eq_left h]
      subst h
      have h2 := ideal_norm_ideal_le_of_fin_place_lem_14 v
      have hlt : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
      have diff_on_diff_exists_lem_8 : Real.log (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := (Real.log_pos hlt).ne'
      have h_log_hyp_572 : ((Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr diff_on_diff_exists_lem_8
      have core_arithmetic_exists_lem_758 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
      field_simp
    · rw [ite_eq_right (fun h' => h h'.2), ite_eq_right h]
      simp
  · intro v core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset]
    by_contra h_step_hyp_54058
    exact core_arithmetic_eq_lem_15176 (Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => h_step_hyp_54058 h'.1)

private lemma log_sum_mem_lem_48 (N : ℕ) (hN : N ≠ 0) :
    (fun n : ℕ ↦ (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ)) =
      ∑ v ∈ (fin_place_abs_sum_exists_lem (K := K) N hN).toFinset, fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then (1 / k : ℂ) else 0 := by
  funext n
  rw [Finset.sum_apply]
  exact coeff_eq_of_mvpoly_poly_lem_10 N hN n

theorem lseries_log_prop_lem_2 {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeriesSummable (fun n ↦ (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ)) s := by
  rw [log_sum_mem_lem_48 N hN]
  exact LSeriesSummable.sum fun v _ => (lseries_has_sum_sum_mem_lem (ideal_norm_ideal_le_of_fin_place_lem_14 v) hs).summable

open scoped Classical in
theorem prime_spectrum_ideal_norm_mem_of_lseries_log_lem {N : ℕ} (hN : N ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_2 N K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), if (N : 𝓞 K) ∈ v.asIdeal then
        -Complex.log (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 0 := by
  have hB := fin_place_abs_sum_exists_lem (K := K) N hN
  rw [log_sum_mem_lem_48 N hN,
    LSeries_sum fun v _ => (lseries_has_sum_sum_mem_lem (ideal_norm_ideal_le_of_fin_place_lem_14 v) hs).summable,
    finsum_eq_sum_of_support_subset (s := hB.toFinset)]
  · refine Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => ?_
    have h_card_hyp_180 : (N : 𝓞 K) ∈ v.asIdeal := hB.mem_toFinset.mp core_arithmetic_eq_lem_15176
    rw [ite_eq_left h_card_hyp_180]
    exact (lseries_has_sum_sum_mem_lem (ideal_norm_ideal_le_of_fin_place_lem_14 v) hs).tsum_eq
  · intro v core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset]
    by_contra h_step_hyp_54058
    exact core_arithmetic_eq_lem_15176 (ite_eq_right h_step_hyp_54058)

end SchemeSetting

end Deduction
