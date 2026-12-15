module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_fin_place_ideal_norm_eq_lem_6 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have zmodDef_48 : v.valuation F x⁻¹ = WithZero.exp (valPrimeSpectrumDef_6 v x) := by
    rw [map_inv₀, valPrimeSpectrumDef_6, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', zmodDef_48,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ valPrimeSpectrumDef_6 v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ valPrimeSpectrumDef_6 v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma prime_spectrum_ideal_norm_ideal_le_lem_20 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [prime_spectrum_fin_place_ideal_norm_eq_lem_6]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma abelian_heights_le_lem_524 (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h1728 : ht (1728 : F) = log 1728 := by
    have h := log_abs_le_lem_132 (F := F) 1728
    norm_num at h
    exact h
  have h_step_hyp_29194 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := abelian_heights_le_lem_870 x 1728
  linarith

private lemma abelian_heights_le_of_prime_spectrum_val_lem (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (core_arithmetic_eq_lem_15176 : v.valuation F (m : F) ≠ 1) : 1 ≤ valPrimeSpectrumDef_6 v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle core_arithmetic_eq_lem_15176
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [valPrimeSpectrumDef_6]
  omega

private lemma prime_spectrum_ideal_norm_ideal_ne_lem_2 (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_eq_hyp_7622 : ht (m : F) = log m := by
    have h := log_abs_le_lem_132 (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((prime_spectrum_ideal_norm_ideal_le_lem_20 (m : F)).trans h_eq_hyp_7622.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (core_arithmetic_eq_lem_15176 : v ∉ primeSpectrumFinPlaceValDef (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [val_iff_of_prime_spectrum_lem_14 hm0] at core_arithmetic_eq_lem_15176
    exact not_not.1 core_arithmetic_eq_lem_15176
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ primeSpectrumFinPlaceValDef (m : F) := by
    intro v core_arithmetic_eq_lem_15176
    by_contra h
    exact core_arithmetic_eq_lem_15176 (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (valPrimeSpectrumDef_6 v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        primeSpectrumFinPlaceValDef (m : F) := by
    intro v core_arithmetic_eq_lem_15176
    by_contra h
    exact core_arithmetic_eq_lem_15176 (by simp [valPrimeSpectrumDef_6, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with core_arithmetic_eq_lem_15176
  · have h := abelian_heights_le_of_prime_spectrum_val_lem v hm0 core_arithmetic_eq_lem_15176
    have h' : (1 : ℝ) ≤ ((max 0 (valPrimeSpectrumDef_6 v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem abelian_heights_eq_lem_428 : PrimeSpectrumIdealNormIdealStruct26 :=
  fun _ _ _ x m hm ↦ ⟨prime_spectrum_ideal_norm_ideal_le_lem_20 x, abelian_heights_le_lem_524 x, prime_spectrum_ideal_norm_ideal_ne_lem_2 m hm⟩

end Arithmetic2.Variants.MatrixLinearNs12
