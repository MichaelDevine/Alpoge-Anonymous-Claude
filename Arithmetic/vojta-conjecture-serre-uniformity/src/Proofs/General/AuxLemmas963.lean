module
public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

theorem aux_lem_2389 : numberFieldDef_217 := by
  intro k K _ _ _ _ _ n ⟨s, hs⟩
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩

end aux_sym_5167.V.aux_sym_956
