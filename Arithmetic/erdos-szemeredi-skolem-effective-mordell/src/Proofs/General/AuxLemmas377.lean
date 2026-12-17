module
public import Proofs.NumberField.NumberFieldDerivationMatrix
public import Proofs.Derivation.DerivationFinrankLinIndep
public import Proofs.MvPolynomial.MvpolyLocalizationCoeffExists

@[expose] public section
namespace aux_sym_5167.AuxNs416

theorem aux_lem_6449 : AuxNs2554 := by
  intro hK h_step_10585 h_step_13557 k _ _ V τ hτ
  obtain ⟨b⟩ := h_step_10585 k V.K V.dim (hK k V)
  obtain ⟨hT, aux_sym_1508, aux_sym_2511⟩ := AuxNs2554.derivation_eq_lem_29 b h_step_13557 τ hτ
  exact ⟨fun f => AuxNs2554.aux_exists_lem_547 hT f, aux_sym_1508, aux_sym_2511⟩

end aux_sym_5167.AuxNs416
