import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs2
import Proofs.Derivation.DerivationMvpolyPolyNeZero2
set_option autoImplicit false

theorem aux_sym_9017.AuxNs5149.aux_sym_9242 : aux_sym_9017.auxDef_14280 := by
  intro k K _ _ _ _ _ σ _ _ z D aux_sym_4243 O h
  have := h.1
  exact (aux_sym_9017.AuxNs5149.aux_sym_216 z D aux_sym_4243.tb aux_sym_4243.dual O h.2).imp_left fun q a => (q a).imp fun u e => ⟨e.1, by rw [one_mul, pow_one]; exact e.2⟩
