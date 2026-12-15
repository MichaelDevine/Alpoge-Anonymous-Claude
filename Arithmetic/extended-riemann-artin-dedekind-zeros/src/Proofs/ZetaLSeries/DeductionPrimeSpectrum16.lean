import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionIdealNormIdeal
import Proofs.WittSubspace.DeductionIdealLePrime
import Proofs.WittSubspace.DeductionIdealNormIdeal
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdeal
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly

namespace Deduction

namespace ArtinGaloisNs1706

namespace ZetaLSeriesNs42

open NumberField NumberField.InfinitePlace Filter Topology

open IsDedekindDomain ZetaLSeriesNs2

private noncomputable def primeSpectrumDef_16 {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma zeta_lseries_le_of_prime_spectrum_lem {K : Type*} [Field K] [NumberField K] (n : ℕ)
    (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ primeSpectrumDef_16 n v := by
  unfold primeSpectrumDef_16
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma ideal_norm_ideal_mem_of_prime_spectrum_lem_18 {K : Type*} [Field K] [NumberField K] (n : ℕ) (hn : 1 ≤ n)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + primeSpectrumDef_16 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold primeSpectrumDef_16
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma sum_mem_lem_1244 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    primeSpectrumIdealNormIdealDef_6 K n = ∑ v ∈ (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold primeSpectrumIdealNormIdealDef_6
  apply finsum_eq_sum_of_support_subset
  intro v core_arithmetic_eq_lem_15176
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176
  obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at coeff_ne_zero_of_val_lem with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h
  · exact absurd rfl coeff_ne_zero_of_val_lem

private lemma zeta_lseries_eq_lem_40 {K : Type*} [Field K] [NumberField K] (n : ℕ) (B : ℕ)
    (hB : n ≤ B) :
    IsPrimeSpectrumIdealNormIdealLePred12 K n = (((prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) B).toFinset.filter
      (fun v => Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold IsPrimeSpectrumIdealNormIdealLePred12
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Set.Finite.mem_toFinset]
  constructor
  · intro h
    exact ⟨h ▸ hB, h⟩
  · intro h
    exact h.2

private lemma log_sum_mem_lem_44 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    primeSpectrumIdealNormIdealDef_6 K n = IsPrimeSpectrumIdealNormIdealLePred12 K n * Real.log n +
      ∑ v ∈ (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset, primeSpectrumDef_16 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold primeSpectrumIdealNormIdealDef_6 primeSpectrumDef_16
    simp
  rw [sum_mem_lem_1244, Finset.sum_congr rfl (fun v _ => ideal_norm_ideal_mem_of_prime_spectrum_lem_18 n hn v),
    Finset.sum_add_distrib, zeta_lseries_eq_lem_40 n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma log_le_lem_754 {K : Type*} [Field K] [NumberField K] (n : ℕ) :
    IsPrimeSpectrumIdealNormIdealLePred12 K n * Real.log n ≤ primeSpectrumIdealNormIdealDef_6 K n := by
  rw [log_sum_mem_lem_44 n]
  have := Finset.sum_nonneg (fun v (_ : v ∈ (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset) =>
    zeta_lseries_le_of_prime_spectrum_lem n v)
  linarith

theorem dedekind_zeta_prime_spectrum_ideal_le_lem (M : Type*) [Field M] [NumberField M] :
    ∃ C : ℝ, ∀ s : ℝ, 1 < s →
      (Set.univ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 M))).primeIdealZetaSum s ≤
        Real.log (dedekindZeta M s).re + C := by
  set C : ℝ := (({v : HeightOneSpectrum (𝓞 M) | Ideal.absNorm v.asIdeal = 1}.ncard : ℕ) : ℝ)
    with hC
  refine ⟨C, fun s hs => ?_⟩
  set D : ℝ := (Module.finrank ℚ M : ℝ) with hD
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  set b : ℕ → ℝ := fun n => primeSpectrumIdealNormIdealDef_6 M n / Real.log n / (n : ℝ) ^ s with hb
  have hE : LSeries (fun n ↦ (primeSpectrumIdealNormIdealDef_6 M n : ℂ) / (Real.log n : ℂ)) (s : ℂ) =
      ((∑' n, b n : ℝ) : ℂ) := by
    rw [LSeries, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [LSeries.term]
    split_ifs with h
    · simp [hb, h]
    · simp only [hb, Complex.ofReal_div, Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n),
        Complex.ofReal_natCast]
  have hz : dedekindZeta M s = ((Real.exp (∑' n, b n) : ℝ) : ℂ) := by
    rw [ZetaLSeriesNs2.dedekind_zeta_lseries_log_eq_lem (by simpa using hs), hE, Complex.ofReal_exp]
  rw [hz, Complex.ofReal_re, Real.log_exp]
  have polynomial_rings_eq_lem_496 : ∀ n, 0 ≤ b n := fun n =>
    div_nonneg (div_nonneg (finrank_le_lem_152 n) (Real.log_natCast_nonneg n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) s)
  have hbs : Summable b := by
    refine Summable.of_nonneg_of_le polynomial_rings_eq_lem_496 (fun n => ?_)
      ((Real.summable_nat_rpow_inv.mpr hs).mul_left D)
    simp only [hb]
    rw [div_eq_mul_inv _ ((n : ℝ) ^ s)]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    rcases eq_or_lt_of_le (Real.log_natCast_nonneg n) with h | h
    · rw [← h, div_zero]
      exact hD0
    · rw [div_le_iff₀ h]
      calc primeSpectrumIdealNormIdealDef_6 M n ≤ D * ArithmeticFunction.vonMangoldt n := finrank_le_lem_168 n
        _ ≤ D * Real.log n := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hD0
  have hc := WittSubspaceNs4.ideal_norm_ideal_mem_of_prime_spectrum_lem_16 (K := M) Set.univ hs
  have hg : HasSum (fun n : ℕ => b n + (if n = 1 then C else 0)) ((∑' n, b n) + C) :=
    hbs.hasSum.add (hasSum_ite_eq 1 C)
  refine hasSum_le (fun n => ?_) hc hg
  rw [Set.sep_univ]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · have h0 : ((0 : ℕ) : ℝ) ^ (-s) = 0 := by
        rw [Nat.cast_zero]
        exact Real.zero_rpow (by linarith)
      rw [h0, mul_zero]
      have := polynomial_rings_eq_lem_496 0
      simp only [show (0 : ℕ) ≠ 1 from by decide, ↓reduceIte, add_zero]
      exact this
    · have := polynomial_rings_eq_lem_496 1
      simp only [↓reduceIte, Nat.cast_one, Real.one_rpow, mul_one, hC]
      linarith
  · have hn1 : n ≠ 1 := by omega
    simp only [hn1, ↓reduceIte, add_zero, hb]
    have diff_on_diff_exists_lem_8 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h_eq_hyp_322 := log_le_lem_754 (K := M) n
    unfold IsPrimeSpectrumIdealNormIdealLePred12 at h_eq_hyp_322
    have hns : 0 < (n : ℝ) ^ s := Real.rpow_pos_of_pos (by positivity) s
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hns.le
    rw [le_div_iff₀ diff_on_diff_exists_lem_8]
    exact h_eq_hyp_322

end ZetaLSeriesNs42

end ArtinGaloisNs1706

end Deduction
