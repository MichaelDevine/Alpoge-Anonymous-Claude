module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace AuxNs3019.AuxNs4389.aux_sym_7037

def auxDef_7396 (m m' : ℕ) : ℕ := max m ((m' + 1) ^ (m' + 1))

def auxDef_10971 (w : ℕ → ℕ) (m : ℕ) : ℕ := auxDef_7396 m (w m)

end AuxNs3019.AuxNs4389.aux_sym_7037
