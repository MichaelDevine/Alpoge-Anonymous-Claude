import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPolynomialRingsIff
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

private lemma ideal_coeff_sum_mem_lem (c : ZetaLSeriesNs6 K) (m : ℕ) :
    c.coeff m = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) m).toFinset, c.toFun I := by
  rw [coeff, ← finsum_mem_eq_finite_toFinset_sum]
  rfl

private lemma witt_subspace_eq_of_ideal_lem_6 (c : ZetaLSeriesNs6 K) (I : Ideal (𝓞 K)) (k : ℕ) :
    c.toFun (I ^ k) = c.toFun I ^ k := by
  induction k with
  | zero => simpa [Ideal.one_eq_top] using c.map_top
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private lemma ideal_norm_ideal_le_of_fin_place_lem_14 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := ZetaLSeriesNs2.ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
  rw [h]
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf

private lemma sum_mem_lem_968 (c : ZetaLSeriesNs6 K) {n d : ℕ} (hd : d ≠ 0) (hdn : d ≤ n) :
    c.primeSpectrumIdealNormIdealDef d = ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = d then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
  rw [primeSpectrumIdealNormIdealDef, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun v _ => ?_
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hdn) fun k hk hk' => ?_
    rw [if_neg]
    intro h
    simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
    have h2 := ideal_norm_ideal_le_of_fin_place_lem_14 v
    have hlt : k < d := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ Ideal.absNorm v.asIdeal ^ k := Nat.pow_le_pow_left h2 k
        _ = d := h
    have := hk' hk.1
    omega
  · intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    have abs_exists_lem_270 : Ideal.absNorm v.asIdeal ^ k = d := by
      by_contra h
      exact coeff_ne_zero_of_val_lem (if_neg h)
    have schemes_curves_mem_lem_272 : k ≠ 0 := by
      simp only [Finset.mem_Icc] at hk
      omega
    calc Ideal.absNorm v.asIdeal ≤ d :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (abs_exists_lem_270 ▸ dvd_pow_self _ schemes_curves_mem_lem_272)
      _ ≤ n := hdn

open scoped Classical in
private lemma log_sum_mem_lem_6 {n : ℕ} (hn : n ≠ 0) (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = n) :
    Real.log n = ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n, if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.absNorm_bot] at hI
    exact hn hI.symm
  subst hI
  rw [ZetaLSeriesNs2.ideal_norm_ideal_mem_of_prime_spectrum_lem_8 I hI0, finsum_eq_sum_of_support_subset]
  intro v core_arithmetic_eq_lem_15176
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176
  obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
  have hdvd : v.asIdeal ^ k ∣ I := by
    by_contra h
    exact coeff_ne_zero_of_val_lem (if_neg h)
  have schemes_curves_mem_lem_272 : k ≠ 0 := by
    simp only [Finset.mem_Icc] at hk
    omega
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  have hd : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm I :=
    map_dvd Ideal.absNorm ((dvd_pow_self _ schemes_curves_mem_lem_272).trans hdvd)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd

open scoped Classical in
private lemma ideal_sum_mem_of_prime_spectrum_lem_2 (c : ZetaLSeriesNs6 K) {n : ℕ} (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
      (if v.asIdeal ^ k ∣ I then c.toFun I else 0) =
      if Ideal.absNorm v.asIdeal ^ k ∣ n then
        c.toFun v.asIdeal ^ k * c.coeff (n / Ideal.absNorm v.asIdeal ^ k) else 0 := by
  rw [← Finset.sum_filter]
  have hpos : 0 < Ideal.absNorm v.asIdeal ^ k := pow_pos (by have := ideal_norm_ideal_le_of_fin_place_lem_14 v; omega) k
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    subst hm
    rw [Nat.mul_div_cancel_left m hpos, ideal_coeff_sum_mem_lem, Finset.mul_sum, ← witt_subspace_eq_of_ideal_lem_6 c v.asIdeal k]
    symm
    refine Finset.sum_bij (fun J _ => v.asIdeal ^ k * J) ?_ ?_ ?_ ?_
    · intro J matrix_eq_zero_lem_168
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at matrix_eq_zero_lem_168 ⊢
      exact ⟨by rw [_root_.map_mul, _root_.map_pow, matrix_eq_zero_lem_168], dvd_mul_right _ _⟩
    · intro J₁ _ J₂ _ h
      exact mul_left_cancel₀ (pow_ne_zero _ v.ne_bot) h
    · intro I hI
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
      obtain ⟨hIn, J, rfl⟩ := hI
      refine ⟨J, ?_, rfl⟩
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [_root_.map_mul, _root_.map_pow] at hIn
      exact Nat.eq_of_mul_eq_mul_left hpos hIn
    · intro J _
      rw [c.map_mul]
  · rw [Finset.sum_eq_zero]
    intro I hI
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
    obtain ⟨hIn, hdvd⟩ := hI
    have hd := map_dvd Ideal.absNorm hdvd
    rw [_root_.map_pow, hIn] at hd
    exact absurd hd h

open scoped Classical in
theorem log_coeff_sum_mem_lem (c : ZetaLSeriesNs6 K) (n : ℕ) :
    ∑ d ∈ n.divisors, c.primeSpectrumIdealNormIdealDef d * c.coeff (n / d) = c.coeff n * (Real.log n : ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have core_arithmetic_le_lem_1142 : n ≠ 0 := hn.ne'
  have key : ∀ v : HeightOneSpectrum (𝓞 K), ∀ k : ℕ,
      ∑ d ∈ n.divisors, (if Ideal.absNorm v.asIdeal ^ k = d then
        c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) * c.coeff (n / d) =
      ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
        c.toFun I * ((if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ) : ℂ) := by
    intro v k
    have h1 : ∀ I, c.toFun I *
        ((if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ) : ℂ) =
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ) * (if v.asIdeal ^ k ∣ I then c.toFun I else 0) := by
      intro I
      split_ifs <;> simp [mul_comm]
    simp_rw [h1]
    rw [← Finset.mul_sum, ideal_sum_mem_of_prime_spectrum_lem_2 c v k]
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp only [Nat.mem_divisors, core_arithmetic_le_lem_1142, ne_eq, not_false_eq_true, and_true]
    split_ifs <;> ring
  calc ∑ d ∈ n.divisors, c.primeSpectrumIdealNormIdealDef d * c.coeff (n / d)
      = ∑ d ∈ n.divisors, ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
          ∑ k ∈ Finset.Icc 1 n, (if Ideal.absNorm v.asIdeal ^ k = d then
            c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) *
              c.coeff (n / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [sum_mem_lem_968 c (Nat.pos_of_mem_divisors hd).ne' (Nat.divisor_le hd),
          Finset.sum_mul]
        simp_rw [Finset.sum_mul]
    _ = ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset, ∑ k ∈ Finset.Icc 1 n,
          ∑ d ∈ n.divisors, (if Ideal.absNorm v.asIdeal ^ k = d then
            c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) *
              c.coeff (n / d) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset, ∑ k ∈ Finset.Icc 1 n,
          ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
            c.toFun I * ((if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun k _ => key v k
    _ = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset, c.toFun I *
          ((∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset, ∑ k ∈ Finset.Icc 1 n,
            (if v.asIdeal ^ k ∣ I then Real.log (Ideal.absNorm v.asIdeal) else 0 : ℝ)) : ℂ) := by
        simp_rw [Finset.mul_sum]
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ I ∈ (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset,
          c.toFun I * (Real.log n : ℂ) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI
        rw [log_sum_mem_lem_6 core_arithmetic_le_lem_1142 I hI]
        simp only [Complex.ofReal_sum]
    _ = c.coeff n * (Real.log n : ℂ) := by rw [ideal_coeff_sum_mem_lem, Finset.sum_mul]

end ZetaLSeriesNs6

end Deduction
