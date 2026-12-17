import Proofs.IntermediateField.IntermediateFieldMvpolyPoly120
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly58
set_option autoImplicit false
namespace AuxNs2186.AuxNs2661.S
open Set IntermediateField
theorem aux_sym_6146 (aux_sym_3308 : aux_sym_9017.auxDef_9282) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_5818 : aux_sym_9017.auxDef_7142) (sub : aux_sym_9017.auxDef_6731) (aux_sym_4565 : aux_sym_9017.ringHomAlgHomDef_62) : AuxNs2186.S.optionSumDef_3 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n aux_sym_5436 aux_sym_2268 _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact aux_lem_90 aux_sym_3308 aux_sym_1466 aux_sym_5818 sub aux_sym_4565 fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (aux_sym_9017.AuxStruct38.gen w')
    (fun O u m h o => aux_sym_205 u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) aux_sym_5436 (fun q => aux_sym_2268 (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end AuxNs2186.AuxNs2661.S
