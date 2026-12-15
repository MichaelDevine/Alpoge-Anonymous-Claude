import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs2

variable {K : Type*} [Field K] [NumberField K]

private lemma supp_subset_of_mvpoly_poly_lem_6 {M : Type*} [AddCommMonoid M] (f : HeightOneSpectrum (𝓞 K) → ℕ → M)
    (n : ℕ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then f v k else 0) ⊆
      ((prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset : Set (HeightOneSpectrum (𝓞 K))) := by
  intro v core_arithmetic_eq_lem_15176
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176
  obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  by_cases h : Ideal.absNorm v.asIdeal ^ k = n
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · simp [h] at coeff_ne_zero_of_val_lem

private lemma ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, hN⟩ := ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
  rw [hN]
  calc 2 ≤ p := hp.two_le
    _ ≤ p ^ f := Nat.le_self_pow (by omega) _

private lemma prime_spectrum_fin_place_ideal_norm_ne_zero_lem (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
  Real.log_nonneg (by exact_mod_cast (by have := ideal_norm_ideal_le_of_fin_place_lem_14 v; omega :
    1 ≤ Ideal.absNorm v.asIdeal))

private lemma abs_le_of_supp_lem (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) ≤
      Real.log (Ideal.absNorm v.asIdeal) := by
  have h2 := ideal_norm_ideal_le_of_fin_place_lem_14 v
  have diff_on_diff_exists_lem_8 := prime_spectrum_fin_place_ideal_norm_ne_zero_lem v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Nat.pow_right_injective h2 (ha.2.trans hb.2.symm)
  calc ((Finset.filter (fun k => Ideal.absNorm v.asIdeal ^ k = n)
      (Finset.Icc 1 n)).card : ℝ) * Real.log (Ideal.absNorm v.asIdeal)
      ≤ 1 * Real.log (Ideal.absNorm v.asIdeal) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) diff_on_diff_exists_lem_8
    _ = _ := one_mul _

theorem finrank_le_lem_152 (n : ℕ) : 0 ≤ primeSpectrumIdealNormIdealDef_6 K n := by
  unfold primeSpectrumIdealNormIdealDef_6
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact prime_spectrum_fin_place_ideal_norm_ne_zero_lem v
  · exact le_rfl

theorem finrank_le_lem_168 (n : ℕ) :
    primeSpectrumIdealNormIdealDef_6 K n ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  unfold primeSpectrumIdealNormIdealDef_6
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (supp_subset_of_mvpoly_poly_lem_6 (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  have witt_subspace_eq_zero_lem_174 : ∀ v ∈ (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
      v ∉ (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset.filter
        (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k)) →
      (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    intro v core_arithmetic_eq_lem_15176 h_mem_hyp_2832
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply h_mem_hyp_2832
    rw [Finset.mem_filter, Finset.mem_image]
    exact ⟨core_arithmetic_eq_lem_15176, k, hk, h⟩
  rw [← Finset.sum_subset (Finset.filter_subset _ _) witt_subspace_eq_zero_lem_174]
  rcases ((prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset.filter
      (fun v : HeightOneSpectrum (𝓞 K) => n ∈ (Finset.Icc 1 n).image (fun k => Ideal.absNorm v.asIdeal ^ k))).eq_empty_or_nonempty
    with hS | ⟨v0, abs_sum_le_lem_246⟩
  · rw [hS, Finset.sum_empty]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
  obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758, h_step_hyp_28954⟩ := Finset.mem_image.mp (Finset.mem_filter.mp abs_sum_le_lem_246).2
  rw [Finset.mem_Icc] at core_arithmetic_exists_lem_758
  obtain ⟨p, f, hp, hf, hN⟩ := ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v0
  have hn : n = p ^ (f * linear_recurrence_eq_lem_476) := by rw [← h_step_hyp_28954, hN, pow_mul]
  have hΛ : ArithmeticFunction.vonMangoldt n = Real.log p := by
    rw [hn, ArithmeticFunction.vonMangoldt_apply_pow (Nat.mul_ne_zero (by omega) (by omega)),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [hΛ]
  refine (Finset.sum_le_sum fun v _ => abs_le_of_supp_lem v n).trans (ideal_norm_ideal_finrank_le_lem_10 p hp _ ?_)
  intro v core_arithmetic_eq_lem_15176
  obtain ⟨k, hk, h_step_hyp_11634⟩ := Finset.mem_image.mp (Finset.mem_filter.mp core_arithmetic_eq_lem_15176).2
  rw [Finset.mem_Icc] at hk
  have hd : Ideal.absNorm v.asIdeal ∣ n := by
    rw [← h_step_hyp_11634]; exact dvd_pow_self _ (by omega)
  rw [hn] at hd
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h2 := ideal_norm_ideal_le_of_fin_place_lem_14 v
  have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := by
    rintro rfl
    rw [hi, pow_zero] at h2
    omega
  rw [hi]
  exact dvd_pow_self p matrix_linear_eq_zero_lem_1390

end ZetaLSeriesNs2

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

theorem norm_le_lem_810 (c : ZetaLSeriesNs6 K) (n : ℕ) :
    ‖c.primeSpectrumIdealNormIdealDef n‖ ≤ ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n := by
  classical
  unfold primeSpectrumIdealNormIdealDef ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (ZetaLSeriesNs2.supp_subset_of_mvpoly_poly_lem_6
      (fun v k => c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (ZetaLSeriesNs2.supp_subset_of_mvpoly_poly_lem_6 (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_))
  have diff_on_diff_exists_lem_8 := ZetaLSeriesNs2.prime_spectrum_fin_place_ideal_norm_ne_zero_lem v
  split_ifs
  · rw [norm_mul, norm_pow, Complex.norm_of_nonneg diff_on_diff_exists_lem_8]
    exact mul_le_of_le_one_left diff_on_diff_exists_lem_8 (pow_le_one₀ (norm_nonneg _) (c.norm_le_one _))
  · simp

theorem prime_spectrum_ideal_norm_ideal_mem_lem_4 (n : ℕ) : (mvpoly_poly_eq_lem K).primeSpectrumIdealNormIdealDef n = ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n := by
  classical
  unfold primeSpectrumIdealNormIdealDef ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6
  rw [finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (mvpoly_poly_eq_lem K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0)
    (ZetaLSeriesNs2.supp_subset_of_mvpoly_poly_lem_6
      (fun v k => (mvpoly_poly_eq_lem K).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) n),
    finsum_eq_sum_of_support_subset (fun v : HeightOneSpectrum (𝓞 K) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
    (ZetaLSeriesNs2.supp_subset_of_mvpoly_poly_lem_6 (fun v _ => Real.log (Ideal.absNorm v.asIdeal)) n)]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · show (1 : ℂ) ^ k * _ = _
    rw [one_pow, one_mul]
  · simp

end ZetaLSeriesNs6

end Deduction
