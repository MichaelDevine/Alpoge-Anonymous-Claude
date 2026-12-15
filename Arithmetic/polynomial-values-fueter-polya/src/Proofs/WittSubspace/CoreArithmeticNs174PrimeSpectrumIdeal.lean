module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open NumberField IsDedekindDomain

theorem prime_spectrum_ideal_val_ne_zero_lem : FinPlaceIdealNormIdealStruct6 := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have core_arithmetic_eq_lem_15176 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero core_arithmetic_eq_lem_15176).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176, NNReal.coe_zpow, NNReal.coe_natCast]

end Arithmetic2.V.CoreArithmeticNs174
