import Proofs.General.AuxDefs4
import Proofs.Derivation.DerivationMvpolyPoly7

set_option autoImplicit false

theorem aux_sym_7646.aux_lem_7828 : aux_sym_7646.AuxStruct3 → aux_sym_7646.AuxStruct32 → aux_sym_7646.auxDef_13400 → aux_sym_7646.derivationDef_26 :=
  fun _ _ fn k L _ _ _ _ B _ fg => aux_sym_7646.DerivationMvpolyNs28.of_derivation_lem_204 B fg (fn k L B fg)
