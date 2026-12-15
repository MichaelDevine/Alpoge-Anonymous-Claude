import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.WittSubspace.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionIdealCardEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

open IsDedekindDomain

private lemma ideal_norm_ideal_lt_of_prime_spectrum_lem_12 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

private lemma witt_subspace_eq_of_ideal_lem_2 {F : Type} [Field F] [NumberField F] (c : ZetaLSeriesNs6 F) (I : Ideal (𝓞 F))
    (k : ℕ) : c.toFun (I ^ k) = c.toFun I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private lemma ideal_lt_of_prime_spectrum_lem_6 (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 K') :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K'/K))

private lemma ideal_norm_ideal_eq_of_prime_spectrum_lem_4 (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), Ideal.absNorm_pow_inertiaDeg]

private lemma ideal_eq_of_prime_spectrum_lem_16 (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.relNorm (𝓞 K) w.asIdeal = (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  have : (w.under (𝓞 K)).asIdeal.IsMaximal :=
    (w.under (𝓞 K)).isPrime.isMaximal (w.under (𝓞 K)).ne_bot
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), 
    Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal]

private lemma sum_mem_lem_262 (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x j else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x (f * k) else 0 := by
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

private lemma prime_spectrum_ideal_norm_ideal_mem_lem_8 {F : Type} [Field F] [NumberField F] (n : ℕ)
    (h : {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ n}.Finite)
    (t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then t v k else 0) ⊆ ↑h.toFinset := by
  intro v core_arithmetic_eq_lem_15176
  rw [Function.mem_support] at core_arithmetic_eq_lem_15176
  obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero core_arithmetic_eq_lem_15176
  have h1 : Ideal.absNorm v.asIdeal ^ k = n := by
    by_contra h'
    simp [h'] at coeff_ne_zero_of_val_lem
  simp only [Finset.mem_Icc] at hk
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  rw [← h1]
  exact Nat.le_self_pow (by omega) _

theorem sum_mem_of_ideal_lem_12 (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (c : ZetaLSeriesNs6 K) (c' : ZetaLSeriesNs6 K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → ZetaLSeriesNs6 K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).toFun I)
    (T : Finset ℕ) (hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → ArtinGaloisNs1706.IsInfPlaceIdealIdealExistsPred K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p)
    (n : ℕ) (hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n) :
    c'.primeSpectrumIdealNormIdealDef n = ∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', (d χ).primeSpectrumIdealNormIdealDef n := by
  classical
  have hK := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K) n
  have hL := ZetaLSeriesNs2.prime_spectrum_ideal_norm_ideal_le_lem_38 (K := K') n
  have hR : ∀ χ : Gal(K'/K) →* ℂˣ, (d χ).primeSpectrumIdealNormIdealDef n = ∑ v ∈ hK.toFinset,
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
    intro χ
    unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
    exact finsum_eq_sum_of_support_subset _ (prime_spectrum_ideal_norm_ideal_mem_lem_8 n hK
      (fun v k => (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  have h_supp_mem_hyp_58 : ∀ v : HeightOneSpectrum (𝓞 K), (∑ χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K K', ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧
          v.asIdeal.inertiaDegIn (𝓞 K') ∣ k then
        c.toFun v.asIdeal ^ k *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    intro v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · simp only [h, true_and, ite_true]
      simp_rw [hd, mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        ArtinGaloisNs2122.ideal_ncard_mem_of_prime_spectrum_lem hr hab v (Finset.mem_Icc.1 hk).1]
      split_ifs <;> ring
    · simp [h]
  have hA : c'.primeSpectrumIdealNormIdealDef n = ∑ v ∈ hK.toFinset, ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
        c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    unfold ZetaLSeriesNs6.primeSpectrumIdealNormIdealDef
    rw [finsum_eq_sum_of_support_subset _ (prime_spectrum_ideal_norm_ideal_mem_lem_8 n hL
      (fun w k => c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ)))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
    case maps =>
      intro w hw
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
      rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_4 (K := K) w] at hw
      exact le_trans (Nat.le_self_pow (ideal_lt_of_prime_spectrum_lem_6 (K' := K') _).ne' _) hw
    refine Finset.sum_congr rfl fun v _ => ?_
    have h_step_hyp_26934 : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
        (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
          c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [hc', ideal_eq_of_prime_spectrum_lem_16 (K := K) w, ideal_norm_ideal_eq_of_prime_spectrum_lem_4 (K := K) w, hw.2, witt_subspace_eq_of_ideal_lem_2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_mul]
      split_ifs
      · push_cast [Real.log_pow]
        ring
      · rfl
    rw [Finset.sum_congr rfl h_step_hyp_26934, Finset.sum_const, nsmul_eq_mul]
    have hG : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
              (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0) =
        ((v.asIdeal.primesOver (𝓞 K')).ncard : ℂ) * ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · push_cast
        ring
      · simp
    rw [hG]
    by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
        else 0) = 0
    · rw [hc0, mul_zero, mul_zero]
    congr 1
    obtain ⟨k, hk, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
    have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n := by
      by_contra h
      simp [h] at coeff_ne_zero_of_val_lem
    simp only [Finset.mem_Icc] at hk
    have hle : ∀ w : HeightOneSpectrum (𝓞 K'), w.under (𝓞 K) = v →
        Ideal.absNorm w.asIdeal ≤ n := by
      intro w hw
      rw [ideal_norm_ideal_eq_of_prime_spectrum_lem_4 (K := K) w, hw, ← h1]
      exact Nat.pow_le_pow_right (ideal_norm_ideal_lt_of_prime_spectrum_lem_12 v).le (Nat.le_mul_of_pos_right _ (by omega))
    have h_closed_hyp_32 : v.asIdeal.primesOver (𝓞 K') = (fun w : HeightOneSpectrum (𝓞 K') => w.asIdeal) ''
        ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
      ext Q
      constructor
      · rintro ⟨hQ, hlo⟩
        have coeff_ne_zero_of_val_lem : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
        let w : HeightOneSpectrum (𝓞 K') := ⟨Q, hQ, coeff_ne_zero_of_val_lem⟩
        have hw : w.under (𝓞 K) = v :=
          HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
          rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have core_arithmetic_exists_lem_718 : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal core_arithmetic_exists_lem_718).symm⟩⟩
    rw [h_closed_hyp_32, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
      Set.ncard_coe_finset]
  rw [hA, Finset.sum_congr rfl fun χ _ => hR χ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [h_supp_mem_hyp_58 v]
  have core_arithmetic_eq_of_has_deriv_lem_2 := sum_mem_lem_262 (Ideal.absNorm v.asIdeal) (v.asIdeal.inertiaDegIn (𝓞 K')) n
    (ideal_norm_ideal_lt_of_prime_spectrum_lem_12 v) (ideal_lt_of_prime_spectrum_lem_6 v) (fun j => c.toFun v.asIdeal ^ j *
      ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  beta_reduce at core_arithmetic_eq_of_has_deriv_lem_2
  exact core_arithmetic_eq_of_has_deriv_lem_2.symm

end

end Deduction.WittSubspaceNs668
