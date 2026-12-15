module
public import Proofs.AbelianHeights.MatrixLinearNs1572DefsPrimeSpectrumPrime

@[expose] public section

namespace Corollaries.MatrixLinearNs1572

open NumberField IsDedekindDomain AbcStatement

variable {F : Type} [Field F] [NumberField F]

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_32 (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (IsMatrixLinearExistsPred462 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [IsMatrixLinearExistsPred462]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, IsMatrixLinearExistsPred462, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with core_arithmetic_exists_lem_758 | core_arithmetic_exists_lem_758
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast core_arithmetic_exists_lem_758) hL.le)]
    have matrix_linear_eq_lem_14132 : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg core_arithmetic_exists_lem_758
    rw [matrix_linear_eq_lem_14132]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast core_arithmetic_exists_lem_758.le) hL.le),
      Int.toNat_eq_zero.2 core_arithmetic_exists_lem_758.le]
    simp

private lemma prime_spectrum_fin_place_log_height_le_lem (y : F) : IsPrimeSpectrumIdealNormIdealLtPred y ≤ ht y := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (IsMatrixLinearExistsPred462 (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← fin_place_ideal_norm_eq_of_prime_spectrum_lem_32]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma abelian_heights_eq_lem_2384 (y : F) : valDef_12 y = IsPrimeSpectrumIdealNormIdealLtPred y⁻¹ := by
  simp [valDef_12, IsPrimeSpectrumIdealNormIdealLtPred, primeSpectrumValPrimeSpectrumDef, IsMatrixLinearExistsPred462, map_inv₀, WithZero.log_inv]

theorem log_height_eq_lem_54 : AbelianHeightsStruct102 := by
  intro F _ _ y
  refine ⟨prime_spectrum_fin_place_log_height_le_lem y, fun _ ↦ ?_⟩
  rw [abelian_heights_eq_lem_2384, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact prime_spectrum_fin_place_log_height_le_lem y⁻¹

end Corollaries.MatrixLinearNs1572
