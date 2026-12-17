module
public import Proofs.WittVector.WittNumberFieldPlaceDefs2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_286
open NumberField IsDedekindDomain

theorem aux_sym_5189 : numberFieldPlaceIdealDef_9 := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have aux_sym_6589 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero aux_sym_6589).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ aux_sym_6589, NNReal.coe_zpow, NNReal.coe_natCast]

end aux_sym_5167.V.aux_sym_286
