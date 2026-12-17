module
public import Proofs.NumberField.NumberFieldFinrankIdeal18

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma place_ideal_lem_6 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x) =
      ((max 0 (-aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have aux_sym_1515 : v.valuation F x = WithZero.exp (-aux_sym_7900 v x) := by
    rw [aux_sym_7900, neg_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', aux_sym_1515,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ (-aux_sym_7900 v x) : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v x))) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma ideal_log_lem (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ((max 0 (-aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite := by
  have hfin : (Function.support fun w : FinitePlace F => posLog (w x)).Finite := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  have h := hfin.preimage (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn
  simp_rw [← place_ideal_lem_6]
  exact h

private lemma finrank_ideal_le_lem_12 (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      ht x := by
  rw [ht, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [place_ideal_lem_6]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

theorem aux_le_lem_10265 (x : F) {M : ℕ} (hM : 1 ≤ M) :
    auxDef_3661 {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v x ≤ -(M : ℤ)} ≤ ht x / M := by
  set S := {v : HeightOneSpectrum (𝓞 F) | aux_sym_7900 v x ≤ -(M : ℤ)}
  set g : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => ((max 0 (-aux_sym_7900 v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) with hg
  have h_step_52482 : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  have h_step_50163 : (Function.support g).Finite := ideal_log_lem x
  have hg0 : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (by exact_mod_cast le_max_left 0 (-aux_sym_7900 v x)) (hN v)
  have aux_sym_2202 : ∀ v, S.indicator (fun v => log (Ideal.absNorm v.asIdeal : ℝ)) v ≤
      g v * (M : ℝ)⁻¹ := by
    intro v
    by_cases aux_sym_6589 : v ∈ S
    · rw [Set.indicator_of_mem aux_sym_6589, ← div_eq_mul_inv, le_div_iff₀ h_step_52482]
      have hv' : (M : ℤ) ≤ max 0 (-aux_sym_7900 v x) :=
        le_max_of_le_right (by simp only [S, Set.mem_ofPred_eq] at aux_sym_6589; omega)
      have hv'' : (M : ℝ) ≤ ((max 0 (-aux_sym_7900 v x) : ℤ) : ℝ) := by exact_mod_cast hv'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv'' (hN v)
    · rw [Set.indicator_of_notMem aux_sym_6589]
      exact mul_nonneg (hg0 v) (inv_nonneg.mpr h_step_52482.le)
  have hsum : (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (∑ᶠ v, g v) * (M : ℝ)⁻¹ := by
    rw [finsum_mem_def, finsum_mul]
    refine finsum_le_finsum ?_ ?_ aux_sym_2202
    · refine h_step_50163.subset fun v aux_sym_6589 => ?_
      by_contra h0
      simp only [Function.mem_support, not_not] at h0 aux_sym_6589
      have := aux_sym_2202 v
      rw [h0, zero_mul] at this
      exact aux_sym_6589 (le_antisymm this (Set.indicator_nonneg (fun _ _ => hN _) v))
    · exact (h_step_50163.subset (Function.support_mul_subset_left _ _))
  have h_step_43670 := finrank_ideal_le_lem_12 x
  unfold auxDef_3661
  rw [div_le_div_iff₀ hd h_step_52482]
  rw [div_le_iff₀ hd] at h_step_43670
  rw [← div_eq_mul_inv, le_div_iff₀ h_step_52482] at hsum
  calc (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) * M ≤ ∑ᶠ v, g v := hsum
    _ ≤ ht x * finrank ℚ F := h_step_43670

end AuxNs3019
