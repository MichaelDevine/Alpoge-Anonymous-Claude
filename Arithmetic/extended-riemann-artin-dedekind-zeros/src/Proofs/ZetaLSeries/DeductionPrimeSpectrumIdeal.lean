import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs2

noncomputable def IsPrimeSpectrumIdealNormIdealLePred12 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ({v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n}.ncard : ℝ)

variable {K : Type} [Field K] [NumberField K]

private lemma ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

private noncomputable def IsPrimeSpectrumIdealNormIdealLePred2 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  ∑ k ∈ Finset.Ioc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

private lemma prime_spectrum_ideal_norm_ideal_le_lem_24 (n : ℕ) (v : HeightOneSpectrum (𝓞 K)) : 0 ≤ IsPrimeSpectrumIdealNormIdealLePred2 n v := by
  unfold IsPrimeSpectrumIdealNormIdealLePred2
  refine Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

private lemma ideal_norm_ideal_mem_of_prime_spectrum_lem (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if Ideal.absNorm v.asIdeal = n then Real.log n else 0) + IsPrimeSpectrumIdealNormIdealLePred2 n v := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons, pow_one]
  unfold IsPrimeSpectrumIdealNormIdealLePred2
  congr 1
  split_ifs with h
  · rw [h]
  · rfl

private lemma sum_mem_lem_1048 (n : ℕ) :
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

private lemma zeta_lseries_eq_lem_84 (n : ℕ) (B : ℕ) (hB : n ≤ B) :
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

private lemma log_sum_mem_lem_32 (n : ℕ) :
    primeSpectrumIdealNormIdealDef_6 K n = IsPrimeSpectrumIdealNormIdealLePred12 K n * Real.log n +
      ∑ v ∈ (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset, IsPrimeSpectrumIdealNormIdealLePred2 n v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold primeSpectrumIdealNormIdealDef_6 IsPrimeSpectrumIdealNormIdealLePred2
    simp
  rw [sum_mem_lem_1048, Finset.sum_congr rfl (fun v _ => ideal_norm_ideal_mem_of_prime_spectrum_lem n hn v),
    Finset.sum_add_distrib, zeta_lseries_eq_lem_84 n n le_rfl]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem zeta_lseries_eq_zero_lem_6 : IsPrimeSpectrumIdealNormIdealLePred12 K 0 = 0 ∧ IsPrimeSpectrumIdealNormIdealLePred12 K 1 = 0 := by
  have key : ∀ n : ℕ, n < 2 → IsPrimeSpectrumIdealNormIdealLePred12 K n = 0 := by
    intro n hn
    unfold IsPrimeSpectrumIdealNormIdealLePred12
    have : {v : HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = n} = ∅ := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := ideal_norm_ideal_le_of_fin_place_lem_14 v
      omega
    rw [this, Set.ncard_empty, Nat.cast_zero]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩

theorem finrank_log_le_lem_14 (n : ℕ) :
    0 ≤ primeSpectrumIdealNormIdealDef_6 K n - IsPrimeSpectrumIdealNormIdealLePred12 K n * Real.log n ∧
      primeSpectrumIdealNormIdealDef_6 K n - IsPrimeSpectrumIdealNormIdealLePred12 K n * Real.log n ≤
        Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n := by
  constructor
  · rw [log_sum_mem_lem_32 n, add_sub_cancel_left]
    exact Finset.sum_nonneg fun v _ => prime_spectrum_ideal_norm_ideal_le_lem_24 n v
  · have h1 : 0 ≤ IsPrimeSpectrumIdealNormIdealLePred12 K n * Real.log n :=
      mul_nonneg (by unfold IsPrimeSpectrumIdealNormIdealLePred12; positivity) (Real.log_natCast_nonneg n)
    linarith [finrank_le_lem_168 (K := K) n]

theorem log_eq_of_prime_lem_18 (p : ℕ) (hp : p.Prime) :
    primeSpectrumIdealNormIdealDef_6 K p = IsPrimeSpectrumIdealNormIdealLePred12 K p * Real.log p := by
  rw [log_sum_mem_lem_32 p]
  have : ∀ v : HeightOneSpectrum (𝓞 K), IsPrimeSpectrumIdealNormIdealLePred2 p v = 0 := by
    intro v
    unfold IsPrimeSpectrumIdealNormIdealLePred2
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h ▸ hp)
      omega
    · rfl
  simp [this]

theorem sum_mem_lem_374 (x : ℝ) (hx : 0 ≤ x) :
    ∑ n ∈ Finset.Iic ⌊x⌋₊, IsPrimeSpectrumIdealNormIdealLePred12 K n = (IsPrimeSpectrumGaloisIdealNormLePred (K := K) Set.univ x : ℝ) := by
  classical
  set S := (prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) ⌊x⌋₊).toFinset with hS
  have hc : IsPrimeSpectrumGaloisIdealNormLePred (K := K) Set.univ x = S.card := by
    unfold IsPrimeSpectrumGaloisIdealNormLePred
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_univ, true_and, Set.mem_ofPred_eq, hS, Set.Finite.coe_toFinset]
    exact (Nat.le_floor_iff hx).symm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [zeta_lseries_eq_lem_84 n ⌊x⌋₊ (Finset.mem_Iic.mp hn)]
  · intro v core_arithmetic_eq_lem_15176
    have hv' : v ∈ S := Finset.mem_coe.mp core_arithmetic_eq_lem_15176
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv')

end ZetaLSeriesNs2

end Deduction
