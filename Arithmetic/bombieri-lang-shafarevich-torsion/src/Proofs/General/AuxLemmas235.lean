import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs5
import Proofs.Valuation.ValuationDerivationMvpoly6
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5207

theorem aux_sym_7565 : aux_sym_9017.auxDef_11963 := by
  intro F K _ _ _ _ _ κ _ _ z D aux_sym_4243 O o a a0 u m
  obtain ⟨l, e, h, p, ⟨δ, q⟩, r, s, t⟩ := aux_sym_216 aux_sym_4243.tb aux_sym_4243.dual o a0 m
  exact ⟨l, e, h, δ, ⟨⟨one_ne_zero, fun j => (p j).1⟩, ⟨⟨none, rfl⟩, fun j => ⟨some j, (one_mul _).symm⟩⟩, q, r⟩, fun j => (p j).2, s, t⟩

end aux_sym_9017.AuxNs5207
