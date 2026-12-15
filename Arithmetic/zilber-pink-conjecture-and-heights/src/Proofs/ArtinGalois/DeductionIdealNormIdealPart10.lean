import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly
import Proofs.ArtinGalois.DeductionArtinGalois146

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  obtain ⟨p, f, hp, hf, h⟩ := ZetaLSeriesNs2.ideal_norm_ideal_lt_of_prime_spectrum_lem_6 v
  rw [h]
  exact hp.two_le.trans (Nat.le_self_pow hf.ne' p)

open scoped Classical in
private lemma ideal_norm_ideal_exists_of_prime_spectrum_lem_4 (σ : Gal(L/K)) (n : ℕ) :
    IsPrimeSpectrumIdealNormIdealExistsPred22 σ n = ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold IsPrimeSpectrumIdealNormIdealExistsPred22
  apply finsum_eq_sum_of_support_subset
  intro v core_arithmetic_eq_lem_15176
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176
  obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
  rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  split_ifs at coeff_ne_zero_of_val_lem with h
  · rw [Finset.mem_Icc] at hk
    calc Ideal.absNorm v.asIdeal ≤ Ideal.absNorm v.asIdeal ^ k :=
          Nat.le_self_pow (by omega) _
      _ = n := h.1
  · exact absurd rfl coeff_ne_zero_of_val_lem

private lemma sum_mem_lem_1440 (n : ℕ) :
    ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n = ∑ v ∈ (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n).toFinset,
      ∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  unfold ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6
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

open scoped Classical in
private lemma artin_galois_eq_lem_2086 (σ : Gal(L/K)) (n B : ℕ) (hB : n ≤ B) :
    (idealNormIdealNcardDef σ n : ℝ) = (((ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) B).toFinset.filter
      (fun v => v ∈ primeSpectrumGaloisDef σ ∧ Ideal.absNorm v.asIdeal = n)).card : ℝ) := by
  unfold idealNormIdealNcardDef
  rw [← Set.ncard_coe_finset]
  congr 2
  ext v
  simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, Finset.coe_filter,
    Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 ▸ hB, h1, h2⟩
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, h2⟩

open scoped Classical in
private lemma ideal_norm_ideal_mem_of_prime_spectrum_lem_18 (σ : Gal(L/K)) (n : ℕ) (hn : 1 ≤ n) (v : HeightOneSpectrum (𝓞 K)) :
    (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) =
      (if v ∈ primeSpectrumGaloisDef σ ∧ Ideal.absNorm v.asIdeal = n then Real.log n else 0) +
      ∑ k ∈ Finset.Ioc 1 n,
        if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  rw [Finset.Icc_eq_cons_Ioc hn, Finset.sum_cons]
  congr 1
  simp only [pow_one, exists_eq_left]
  split_ifs with h1 h2 h2
  · rw [h1.1]
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

theorem log_prime_le_lem_8 (σ : Gal(L/K)) (n : ℕ) : 0 ≤ IsPrimeSpectrumIdealNormIdealExistsPred22 σ n := by
  unfold IsPrimeSpectrumIdealNormIdealExistsPred22
  refine finsum_nonneg fun v => Finset.sum_nonneg fun k _ => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem log_eq_of_prime_lem_8 (σ : Gal(L/K)) {p : ℕ} (hp : p.Prime) :
    IsPrimeSpectrumIdealNormIdealExistsPred22 σ p = (idealNormIdealNcardDef σ p : ℝ) * Real.log p := by
  classical
  rw [ideal_norm_ideal_exists_of_prime_spectrum_lem_4, artin_galois_eq_lem_2086 σ p p le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ideal_norm_ideal_mem_of_prime_spectrum_lem_18 σ p hp.one_lt.le v]
  have : (∑ k ∈ Finset.Ioc 1 p,
      if Ideal.absNorm v.asIdeal ^ k = p ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ primeSpectrumGaloisDef τ then
        Real.log (Ideal.absNorm v.asIdeal) else 0) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    split_ifs with h
    · have := Nat.Prime.eq_one_of_pow (h.1 ▸ hp)
      omega
    · rfl
  rw [this, add_zero]

theorem log_le_lem_326 (σ : Gal(L/K)) (n : ℕ) :
    (idealNormIdealNcardDef σ n : ℝ) * Real.log n ≤ IsPrimeSpectrumIdealNormIdealExistsPred22 σ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using log_prime_le_lem_8 σ 0
  rw [ideal_norm_ideal_exists_of_prime_spectrum_lem_4, artin_galois_eq_lem_2086 σ n n le_rfl, ← nsmul_eq_mul, ← Finset.sum_const,
    Finset.sum_filter]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [ideal_norm_ideal_mem_of_prime_spectrum_lem_18 σ n hn v]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => ?_)
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem artin_galois_le_lem_2352 (σ : Gal(L/K)) (n : ℕ) :
    IsPrimeSpectrumIdealNormIdealExistsPred22 σ n ≤ ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n := by
  classical
  rw [ideal_norm_ideal_exists_of_prime_spectrum_lem_4, sum_mem_lem_1440]
  refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem finrank_card_le_lem_44 (σ : Gal(L/K)) (n : ℕ) :
    (Nat.card Gal(L/K) : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n ≤
      Module.finrank ℚ L * ArithmeticFunction.vonMangoldt n := by
  have h1 := artin_galois_le_lem_2352 σ n
  have h2 := ZetaLSeriesNs2.finrank_le_lem_168 (K := K) n
  have hG : (Nat.card Gal(L/K) : ℝ) = Module.finrank K L := by
    rw [IsGalois.card_aut_eq_finrank]
  have hfr : (Module.finrank ℚ L : ℝ) = Module.finrank ℚ K * Module.finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
  rw [hG, hfr]
  calc (Module.finrank K L : ℝ) * IsPrimeSpectrumIdealNormIdealExistsPred22 σ n
      ≤ Module.finrank K L * (Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by ring

private lemma ideal_norm_ideal_iff_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 K)) (x : ℝ) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ x ↔ Ideal.absNorm v.asIdeal ≤ ⌊x⌋₊ := by
  rcases le_or_gt 0 x with hx | hx
  · exact (Nat.le_floor_iff hx).symm
  · have h2 := ideal_norm_ideal_le_of_prime_spectrum_lem_2 v
    rw [Nat.floor_of_nonpos hx.le]
    constructor
    · intro h
      have : (0 : ℝ) ≤ Ideal.absNorm v.asIdeal := Nat.cast_nonneg _
      linarith
    · intro h
      omega

theorem sum_mem_lem_484 (σ : Gal(L/K)) (x : ℝ) :
    (IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x : ℝ) = ∑ n ∈ Finset.Iic ⌊x⌋₊, (idealNormIdealNcardDef σ n : ℝ) := by
  classical
  set S := (ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) ⌊x⌋₊).toFinset.filter (fun v => v ∈ primeSpectrumGaloisDef σ)
    with hS
  have hc : IsPrimeSpectrumGaloisIdealNormLePred (primeSpectrumGaloisDef σ) x = S.card := by
    unfold IsPrimeSpectrumGaloisIdealNormLePred
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp only [Set.mem_sep_iff, Set.mem_ofPred_eq, hS, Finset.coe_filter,
      Set.Finite.mem_toFinset, ideal_norm_ideal_iff_of_prime_spectrum_lem]
    exact and_comm
  rw [hc, Finset.card_eq_sum_card_fiberwise (f := fun v => Ideal.absNorm v.asIdeal)
    (t := Finset.Iic ⌊x⌋₊), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [artin_galois_eq_lem_2086 σ n ⌊x⌋₊ (Finset.mem_Iic.mp hn), hS, Finset.filter_filter]
  · intro v core_arithmetic_eq_lem_15176
    have hv' : v ∈ S := Finset.mem_coe.mp core_arithmetic_eq_lem_15176
    rw [hS, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hv'
    exact Finset.mem_coe.mpr (Finset.mem_Iic.mpr hv'.1)

end

end ArtinGaloisNs2122
end Deduction
