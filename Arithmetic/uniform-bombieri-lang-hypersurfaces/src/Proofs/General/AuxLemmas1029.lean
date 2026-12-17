import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly115
import Proofs.Valuation.ValuationDerivationMvpolyLe5
set_option autoImplicit false

namespace AuxNs2186.AuxNs490.P

theorem aux_sym_8170 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_1508 : aux_sym_9017.auxDef_13631) (aux_sym_9394 : aux_sym_9017.cardDef_144) : AuxNs2186.P.prodDef_74 := by
  intro k K _ _ _ _ _ σ _ _ z D f μ O h D' m g e o f' hh e0
  exact prod_iff_of_derivation_lem aux_sym_7649 aux_sym_9242 aux_sym_1466 aux_sym_1508 aux_sym_9394 f (AuxNs2186.P.aux_sym_9748 O) (fun _ _ _ u q => aux_le_lem_220 u q) (aux_le_lem_2129 m (μ O)) g o f' hh e0
end AuxNs2186.AuxNs490.P
