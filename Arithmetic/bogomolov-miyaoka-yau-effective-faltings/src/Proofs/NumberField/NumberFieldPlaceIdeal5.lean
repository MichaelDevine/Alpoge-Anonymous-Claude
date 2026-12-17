import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace56

namespace aux_sym_5167.AuxNs436

open NumberField IsDedekindDomain

theorem AuxNs3276 : AuxNs6724 := by
  intro F _ _ w
  obtain ⟨π, hπ⟩ := (FinitePlace.maximalIdeal w).valuation_exists_uniformizer F
  refine ⟨π, ?_⟩
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', hπ,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [NNReal.coe_zpow, NNReal.coe_natCast]
  convert zpow_neg_one (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) using 2
  first
    | rfl
    | simp [WithZero.exp]

end aux_sym_5167.AuxNs436
