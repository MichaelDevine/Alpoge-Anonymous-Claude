module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField16

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma log_eq_lem {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem ideal_log_lt_lem (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem aux_sym_8172 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(aux_sym_7900 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have aux_sym_6589 : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow, Real.log_zpow,
    log_eq_lem, aux_sym_7900, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem place_ideal_lem_12 (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(aux_sym_7900 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [aux_sym_8172 hx v,
      max_mul_of_nonneg _ _ (ideal_log_lt_lem v).le, zero_mul]

theorem place_sum_eq_lem_2 (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end AuxNs3019
