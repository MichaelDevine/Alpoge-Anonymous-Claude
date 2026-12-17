module
public import Proofs.NumberField.NumberFieldPolyFinrank6

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

private theorem place_ideal_le_lem {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (aux_sym_6589 : v.valuation F y < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖FinitePlace.embedding v y⁻¹‖ := by
  rw [FinitePlace.norm_embedding', map_inv₀]
  have hx0 : v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h_step_23457 : (v.valuation F y)⁻¹ ≠ 0 := inv_ne_zero hx0
  have hx1 : 1 < (v.valuation F y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 aux_sym_6589
  rw [WithZeroMulInt.toNNReal_neg_apply _ h_step_23457]
  have hk : 1 ≤ (WithZero.unzero h_step_23457).toAdd := by
    have h1 : (1 : Multiplicative ℤ) < WithZero.unzero h_step_23457 := by
      rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
      exact hx1
    exact h1
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  push_cast
  simpa using zpow_le_zpow_right₀ hN hk

private theorem place_ideal_le_lem_5 {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (aux_sym_6589 : v.valuation F y < 1) :
    log (Ideal.absNorm v.asIdeal) ≤ log⁺ ‖FinitePlace.embedding v y⁻¹‖ := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  exact (log_le_log hN (place_ideal_le_lem hy v aux_sym_6589)).trans (le_max_right _ _)

theorem aux_lem_14250 : numberFieldDef_15 := by
  intro F _ _ y hy
  classical
  unfold sumDef_48 ht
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
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset fun v aux_sym_6589 h => ?_
    exact aux_sym_6589 (by simp [FinitePlace.equivHeightOneSpectrum_symm_apply] at h; simp [h])
  have key : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) ≤
      log⁺ ‖FinitePlace.embedding v y⁻¹‖ := fun v => by
    rw [finsum_eq_if]
    split_ifs with aux_sym_6589
    · exact place_ideal_le_lem_5 hy v aux_sym_6589
    · exact posLog_nonneg
  refine finsum_le_finsum (hg.subset fun v aux_sym_6589 => ?_) hg key
  have hv' : v.valuation F y < 1 := by
    by_contra h
    exact aux_sym_6589 (by simp [finsum_eq_if, h])
  have hN : 0 < log (Ideal.absNorm v.asIdeal) := by
    exact log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact (hN.trans_le (place_ideal_le_lem_5 hy v hv')).ne'

end AuxNs3019
