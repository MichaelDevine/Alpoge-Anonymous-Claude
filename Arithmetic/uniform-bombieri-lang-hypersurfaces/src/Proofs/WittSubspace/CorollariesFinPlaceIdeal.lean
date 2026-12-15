module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

private theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_34 (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    ‖FinitePlace.embedding v x‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 v x) := by
  obtain ⟨a, ha⟩ : ∃ a, v.valuation F x = WithZero.exp a :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)).symm⟩
  rw [FinitePlace.norm_embedding', ha, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [valPrimeSpectrumDef_6, ha, WithZero.log_exp, neg_neg]
  rfl

private theorem prime_spectrum_abs_ne_zero_lem_8 (x : F) :
    {v : HeightOneSpectrum (𝓞 F) | valPrimeSpectrumDef_6 v x ≠ 0}.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  refine ((FinitePlace.hasFiniteMulSupport hx).preimage
    FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v core_arithmetic_eq_lem_15176 => ?_
  change ‖FinitePlace.embedding v x‖ ≠ 1
  rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_34 v hx, Ne, zpow_eq_one_iff_right₀ (by positivity)
    (mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne'), neg_eq_zero]
  exact core_arithmetic_eq_lem_15176

private theorem prime_spectrum_abs_ne_zero_lem_6 (j : F) :
    {v : HeightOneSpectrum (𝓞 F) | IsPrimeSpectrumLtPred v j} ⊆
      {v | valPrimeSpectrumDef_6 v j ≠ 0} ∪ {v | valPrimeSpectrumDef_6 v (j - 1728) ≠ 0} := by
  rintro v (h | h | h)
  · exact Or.inl (ne_of_lt h)
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)
theorem ideal_norm_ideal_finrank_mem_lem_12 (M p : ℕ) (j : F) : (IsPrimeSpectrumAbsEqZeroPred M p j).Finite := by
  refine ((prime_spectrum_abs_ne_zero_lem_8 j).union (prime_spectrum_abs_ne_zero_lem_8 (j - 1728))).subset ?_
  rintro v ⟨-, h | h | h⟩
  · exact Or.inl (ne_of_lt (neg_pos.mp h.1))
  · exact Or.inl (ne_of_gt h.1)
  · exact Or.inr (ne_of_gt h.1)

theorem ideal_norm_ideal_finrank_mem_lem_2 (M p : ℕ) (j : F) :
    IsPrimeSpectrumIdealNormIdealEqZeroPred2 M p j = (∑ᶠ v ∈ IsPrimeSpectrumAbsEqZeroPred M p j, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

theorem ideal_norm_ideal_finrank_mem_lem_8 (M p : ℕ) (j₁ j₂ : F) : (primeSpectrumDef_18 M p j₁ j₂).Finite := by
  refine (((prime_spectrum_abs_ne_zero_lem_8 j₁).union (prime_spectrum_abs_ne_zero_lem_8 (j₁ - 1728))).union
    ((prime_spectrum_abs_ne_zero_lem_8 j₂).union (prime_spectrum_abs_ne_zero_lem_8 (j₂ - 1728)))).subset ?_
  rintro v ⟨-, -, -, h | h⟩
  · exact Or.inl (prime_spectrum_abs_ne_zero_lem_6 j₁ h)
  · exact Or.inr (prime_spectrum_abs_ne_zero_lem_6 j₂ h)

theorem ideal_norm_ideal_finrank_mem_lem_10 (M p : ℕ) (j₁ j₂ : F) :
    IsPrimeSpectrumIdealNormIdealEqZeroPred M p j₁ j₂ =
      (∑ᶠ v ∈ primeSpectrumDef_18 M p j₁ j₂, log (Ideal.absNorm v.asIdeal)) / finrank ℚ F :=
  rfl

end Corollaries
