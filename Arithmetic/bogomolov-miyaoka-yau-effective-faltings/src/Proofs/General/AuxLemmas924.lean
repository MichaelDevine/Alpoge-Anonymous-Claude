import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

theorem aux_lem_29539 : auxDef_12368 := by
  intro k _ hk hc
  refine ⟨hk, hc, RatFunc.X, RatFunc.transcendental_X, ?_⟩
  have : FunctionField k (RatFunc k) := Module.Finite.self (RatFunc k)
  exact FunctionField.FiniteDimensional.adjoin_X

end aux_sym_5167.AuxNs6291
