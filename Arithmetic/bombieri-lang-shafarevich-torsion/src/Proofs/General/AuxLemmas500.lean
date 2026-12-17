import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65
import Proofs.Derivation.DerivationAlgHomComplexEqZero

namespace aux_sym_4033

theorem aux_lem_30779 : aux_decl_37 := by
  intro k A ι _ _ _ _ _ y D t
  obtain ⟨c, B, aux_sym_9577, d⟩ := DerivationAlgHomNs.all D t
  refine ⟨c, 2 * B * (c + 1), by positivity, fun φ R r l => DerivationAlgHomNs.aux_decl_104 (by positivity) φ fun a => ?_⟩
  obtain ⟨e, b, h⟩ := DerivationAlgHomNs.ex t a
  exact h.aux_sym_39 aux_sym_9577 d φ r l

end aux_sym_4033
