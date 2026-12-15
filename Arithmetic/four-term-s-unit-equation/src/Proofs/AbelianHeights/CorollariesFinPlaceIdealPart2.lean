module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart7

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

variable {F : Type} [Field F] [NumberField F]

private theorem fin_place_ideal_norm_le_of_prime_spectrum_val_lem_4 {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (core_arithmetic_eq_lem_15176 : v.valuation F y < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖FinitePlace.embedding v y⁻¹‖ := by
  rw [FinitePlace.norm_embedding', map_inv₀]
  have hx0 : v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h_log_height_eq_hyp_8 : (v.valuation F y)⁻¹ ≠ 0 := inv_ne_zero hx0
  have hx1 : 1 < (v.valuation F y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 core_arithmetic_eq_lem_15176
  rw [WithZeroMulInt.toNNReal_neg_apply _ h_log_height_eq_hyp_8]
  have hk : 1 ≤ (WithZero.unzero h_log_height_eq_hyp_8).toAdd := by
    have h1 : (1 : Multiplicative ℤ) < WithZero.unzero h_log_height_eq_hyp_8 := by
      rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
      exact hx1
    exact h1
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  push_cast
  simpa using zpow_le_zpow_right₀ hN hk

private theorem fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (core_arithmetic_eq_lem_15176 : v.valuation F y < 1) :
    log (Ideal.absNorm v.asIdeal) ≤ log⁺ ‖FinitePlace.embedding v y⁻¹‖ := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  exact (log_le_log hN (fin_place_ideal_norm_le_of_prime_spectrum_val_lem_4 hy v core_arithmetic_eq_lem_15176)).trans (le_max_right _ _)

theorem finrank_lt_lem_50 : AbelianHeightsStruct10 := by
  intro F _ _ y hy
  classical
  unfold abelianHeightsDef_184 ht
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) ?_
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have hg : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      log⁺ ‖FinitePlace.embedding v y⁻¹‖).Finite := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset fun v core_arithmetic_eq_lem_15176 h => ?_
    exact core_arithmetic_eq_lem_15176 (by simp [FinitePlace.equivHeightOneSpectrum_symm_apply] at h; simp [h])
  have key : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) ≤
      log⁺ ‖FinitePlace.embedding v y⁻¹‖ := fun v => by
    rw [finsum_eq_if]
    split_ifs with core_arithmetic_eq_lem_15176
    · exact fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 hy v core_arithmetic_eq_lem_15176
    · exact posLog_nonneg
  refine finsum_le_finsum (hg.subset fun v core_arithmetic_eq_lem_15176 => ?_) hg key
  have hv' : v.valuation F y < 1 := by
    by_contra h
    exact core_arithmetic_eq_lem_15176 (by simp [finsum_eq_if, h])
  have hN : 0 < log (Ideal.absNorm v.asIdeal) := by
    exact log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact (hN.trans_le (fin_place_ideal_norm_le_of_prime_spectrum_val_lem_14 hy v hv')).ne'

end Corollaries
