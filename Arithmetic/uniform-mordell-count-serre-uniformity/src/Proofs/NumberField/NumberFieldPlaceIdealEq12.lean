module
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain Real

private theorem place_ideal_eq_of_number_field_lem_4 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-aux_sym_7900 v x) := by
  have aux_sym_1515 : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', aux_sym_7900, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ aux_sym_1515]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log aux_sym_1515⟩
  revert aux_sym_1515
  rw [← hk]
  intro aux_sym_1515
  rfl

theorem aux_lem_11741 : numberFieldPlaceDef_12 := by
  intro F _ _ v x hx
  have hN : 0 ≤ aux_sym_4393 v := by
    unfold aux_sym_4393
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [place_ideal_eq_of_number_field_lem_4 v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end aux_sym_5167.AuxNs1866
