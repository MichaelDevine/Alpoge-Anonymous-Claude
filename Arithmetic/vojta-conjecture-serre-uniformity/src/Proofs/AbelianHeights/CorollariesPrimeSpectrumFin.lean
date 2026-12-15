module
public import Proofs.AbelianHeights.CorollariesIdealNormIdeal

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_fin_place_ideal_norm_eq_lem_2 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x) =
      ((max 0 (-valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have zmodDef_48 : v.valuation F x = WithZero.exp (-valPrimeSpectrumDef_6 v x) := by
    rw [valPrimeSpectrumDef_6, neg_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', zmodDef_48,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ (-valPrimeSpectrumDef_6 v x) : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 v x))) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma prime_spectrum_ideal_norm_ideal_eq_lem_6 (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ((max 0 (-valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite := by
  have hfin : (Function.support fun w : FinitePlace F => posLog (w x)).Finite := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  have h := hfin.preimage (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn
  simp_rw [← prime_spectrum_fin_place_ideal_norm_eq_lem_2]
  exact h

private lemma prime_spectrum_ideal_norm_ideal_le_lem_28 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      ht x := by
  rw [ht, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [prime_spectrum_fin_place_ideal_norm_eq_lem_2]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

theorem prime_spectrum_abs_le_lem_2 (x : F) {M : ℕ} (hM : 1 ≤ M) :
    idealNormIdealDiscrDef {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v x ≤ -(M : ℤ)} ≤ ht x / M := by
  set S := {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v x ≤ -(M : ℤ)}
  set g : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => ((max 0 (-valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) with hg
  have h_lt_hyp_2154 : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  have h_supp_eq_hyp_60 : (Function.support g).Finite := prime_spectrum_ideal_norm_ideal_eq_lem_6 x
  have hg0 : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (by exact_mod_cast le_max_left 0 (-valPrimeSpectrumDef_6 v x)) (hN v)
  have matrix_linear_exists_lem_288 : ∀ v, S.indicator (fun v => log (Ideal.absNorm v.asIdeal : ℝ)) v ≤
      g v * (M : ℝ)⁻¹ := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ S
    · rw [Set.indicator_of_mem core_arithmetic_eq_lem_15176, ← div_eq_mul_inv, le_div_iff₀ h_lt_hyp_2154]
      have hv' : (M : ℤ) ≤ max 0 (-valPrimeSpectrumDef_6 v x) :=
        le_max_of_le_right (by simp only [S, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176; omega)
      have hv'' : (M : ℝ) ≤ ((max 0 (-valPrimeSpectrumDef_6 v x) : ℤ) : ℝ) := by exact_mod_cast hv'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv'' (hN v)
    · rw [Set.indicator_of_notMem core_arithmetic_eq_lem_15176]
      exact mul_nonneg (hg0 v) (inv_nonneg.mpr h_lt_hyp_2154.le)
  have hsum : (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (∑ᶠ v, g v) * (M : ℝ)⁻¹ := by
    rw [finsum_mem_def, finsum_mul]
    refine finsum_le_finsum ?_ ?_ matrix_linear_exists_lem_288
    · refine h_supp_eq_hyp_60.subset fun v core_arithmetic_eq_lem_15176 => ?_
      by_contra h0
      simp only [Function.mem_support, not_not] at h0 core_arithmetic_eq_lem_15176
      have := matrix_linear_exists_lem_288 v
      rw [h0, zero_mul] at this
      exact core_arithmetic_eq_lem_15176 (le_antisymm this (Set.indicator_nonneg (fun _ _ => hN _) v))
    · exact (h_supp_eq_hyp_60.subset (Function.support_mul_subset_left _ _))
  have h_eq_hyp_7622 := prime_spectrum_ideal_norm_ideal_le_lem_28 x
  unfold idealNormIdealDiscrDef
  rw [div_le_div_iff₀ hd h_lt_hyp_2154]
  rw [div_le_iff₀ hd] at h_eq_hyp_7622
  rw [← div_eq_mul_inv, le_div_iff₀ h_lt_hyp_2154] at hsum
  calc (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) * M ≤ ∑ᶠ v, g v := hsum
    _ ≤ ht x * finrank ℚ F := h_eq_hyp_7622

end Corollaries
