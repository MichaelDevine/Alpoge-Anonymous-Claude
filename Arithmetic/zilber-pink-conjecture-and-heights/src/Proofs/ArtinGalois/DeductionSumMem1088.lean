import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma sum_mem_lem_1088 (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℝ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk coeff_ne_zero_of_val_lem
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at coeff_ne_zero_of_val_lem
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro linear_recurrence_eq_lem_486 _ _ linear_recurrence_eq_lem_500 _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj coeff_ne_zero_of_val_lem
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at coeff_ne_zero_of_val_lem
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using coeff_ne_zero_of_val_lem
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma ideal_norm_ideal_eq_of_prime_spectrum_lem_34 (w : HeightOneSpectrum (𝓞 L)) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 L) := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(L/K), Ideal.absNorm_pow_inertiaDeg]

private lemma ideal_lt_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 L) :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(L/K))

private lemma ideal_norm_ideal_ne_of_fin_place_lem {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

open scoped Classical in
theorem prime_spectrum_ideal_norm_mem_of_sum_lem (n : ℕ) :
    ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 L n = ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ j ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ j = n ∧ v.asIdeal.inertiaDegIn (𝓞 L) ∣ j then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0 := by
  have hL := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := L) n
  have hK := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n
  unfold ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6
  rw [finsum_eq_sum_of_support_subset _ (s := hL.toFinset) ?polynomialRingsDef_94,
    finsum_eq_sum_of_support_subset _ (s := hK.toFinset) ?submoduleMatrixSubmoduleDef]
  case polynomialRingsDef_94 =>
    intro w hw
    rw [Function.mem_support] at hw
    obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have h1 : Ideal.absNorm w.asIdeal ^ k = n := by
      by_contra h
      simp [h] at coeff_ne_zero_of_val_lem
    simp only [Finset.mem_Icc] at hk
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  case submoduleMatrixSubmoduleDef =>
    intro v core_arithmetic_eq_lem_15176
    rw [Function.mem_support] at core_arithmetic_eq_lem_15176
    obtain ⟨j, hj, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
    have h1 : Ideal.absNorm v.asIdeal ^ j = n := by
      by_contra h
      simp [h] at coeff_ne_zero_of_val_lem
    simp only [Finset.mem_Icc] at hj
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [← h1]
    exact Nat.le_self_pow (by omega) _
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
  case maps =>
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_34 (K := K) w] at hw
    exact le_trans (Nat.le_self_pow (ideal_lt_of_prime_spectrum_lem_2 _).ne' _) hw
  refine Finset.sum_congr rfl fun v _ => ?_
  have h_step_hyp_26934 : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
        Real.log (Ideal.absNorm w.asIdeal) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n
        then (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0 := by
    intro w hw
    rw [Finset.mem_filter] at hw
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_34 (K := K) w, hw.2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← pow_mul, Nat.cast_pow, Real.log_pow]
  rw [Finset.sum_congr rfl h_step_hyp_26934, Finset.sum_const, nsmul_eq_mul]
  rw [sum_mem_lem_1088 _ _ n (ideal_norm_ideal_ne_of_fin_place_lem v) (ideal_lt_of_prime_spectrum_lem_2 v)]
  have h_abs_hyp_36 : ∀ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) *
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    intro k _
    split_ifs <;> push_cast <;> ring
  have hG : (∑ k ∈ Finset.Icc 1 n,
      (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (((v.asIdeal.primesOver (𝓞 L)).ncard * v.asIdeal.inertiaDegIn (𝓞 L) : ℕ) : ℝ) *
          Real.log (Ideal.absNorm v.asIdeal) else 0)) =
      ((v.asIdeal.primesOver (𝓞 L)).ncard : ℝ) * ∑ k ∈ Finset.Icc 1 n,
        (if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
          (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl h_abs_hyp_36
  rw [hG]
  by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n then
        (v.asIdeal.inertiaDegIn (𝓞 L) : ℝ) * Real.log (Ideal.absNorm v.asIdeal) else 0) = 0
  · rw [hc0, mul_zero, mul_zero]
  congr 1
  obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
  have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 L) * k) = n := by
    by_contra h
    simp [h] at coeff_ne_zero_of_val_lem
  simp only [Finset.mem_Icc] at hk
  have hle : ∀ w : HeightOneSpectrum (𝓞 L), w.under (𝓞 K) = v →
      Ideal.absNorm w.asIdeal ≤ n := by
    intro w hw
    rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_34 (K := K) w, hw, ← h1]
    exact Nat.pow_le_pow_right (ideal_norm_ideal_ne_of_fin_place_lem v).le (Nat.le_mul_of_pos_right _ (by omega))
  have h_closed_hyp_32 : v.asIdeal.primesOver (𝓞 L) = (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal) ''
      ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
    ext Q
    constructor
    · rintro ⟨hQ, hlo⟩
      have coeff_ne_zero_of_val_lem : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
      let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, coeff_ne_zero_of_val_lem⟩
      have hw : w.under (𝓞 K) = v :=
        HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
      exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
        rfl⟩
    · rintro ⟨w, hw, rfl⟩
      have core_arithmetic_exists_lem_718 : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
      exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal core_arithmetic_exists_lem_718).symm⟩⟩
  rw [h_closed_hyp_32, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
    Set.ncard_coe_finset]

end

end ArtinGaloisNs2122
end Deduction
