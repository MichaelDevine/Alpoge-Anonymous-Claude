module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrime

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma abelian_heights_eq_lem_4 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem ideal_norm_ideal_lt_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_14 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(valPrimeSpectrumDef_6 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have core_arithmetic_eq_lem_15176 : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow, Real.log_zpow,
    abelian_heights_eq_lem_4, valPrimeSpectrumDef_6, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_28 (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(valPrimeSpectrumDef_6 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_14 hx v,
      max_mul_of_nonneg _ _ (ideal_norm_ideal_lt_of_prime_spectrum_lem_2 v).le, zero_mul]

theorem prime_spectrum_fin_place_finite_of_sum_lem_2 (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end Corollaries
