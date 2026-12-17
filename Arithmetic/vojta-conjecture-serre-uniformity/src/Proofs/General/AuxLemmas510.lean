module
public import Proofs.NumberField.NumberFieldFinrankAlgHom2
public import Proofs.General.AuxLemmas160

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303
open aux_sym_5167.AuxNs416

def auxDef_5271 (b : ℕ) : ℕ := aux_sym_4157.aux_sym_8097 5 (10 ^ 16 * (b + 1) ^ 5)

def auxDef_10577 : Prop := auxDef_6118 auxDef_5271 ∧ numberFieldNormDef auxDef_5271

end aux_sym_5167.V.AuxNs1303
