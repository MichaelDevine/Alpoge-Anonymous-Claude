module
public import Proofs.NumberField.NumberFieldMvpolyPoly89

@[expose] public section

namespace AuxNs3019.AuxNs3904

open NumberField IsDedekindDomain aux_sym_4157

variable {F : Type} [Field F] [NumberField F]

private lemma place_ideal_lem_14 (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (auxDef_10480 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [auxDef_10480]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, auxDef_10480, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with aux_sym_6142 | aux_sym_6142
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast aux_sym_6142) hL.le)]
    have aux_sym_11025 : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg aux_sym_6142
    rw [aux_sym_11025]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast aux_sym_6142.le) hL.le),
      Int.toNat_eq_zero.2 aux_sym_6142.le]
    simp

private lemma aux_le_lem_9087 (y : F) : idealLogDef y ≤ ht y := by
  unfold idealLogDef ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (auxDef_10480 (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← place_ideal_lem_14]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma aux_eq_lem_12243 (y : F) : aux_sym_5075 y = idealLogDef y⁻¹ := by
  simp [aux_sym_5075, idealLogDef, aux_sym_9305, auxDef_10480, map_inv₀, WithZero.log_inv]

theorem aux_lem_28195 : numberFieldDef_79 := by
  intro F _ _ y
  refine ⟨aux_le_lem_9087 y, fun _ ↦ ?_⟩
  rw [aux_eq_lem_12243, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact aux_le_lem_9087 y⁻¹

end AuxNs3019.AuxNs3904
