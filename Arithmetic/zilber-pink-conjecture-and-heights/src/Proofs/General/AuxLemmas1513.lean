import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix29
import Proofs.NumberField.NumberFieldMvpolyPoly137

set_option autoImplicit false
namespace aux_sym_2832.aux_sym_7288
theorem aux_lem_8227 (G : AuxStruct184) (l : aux_sym_3875) (b : aux_sym_10213) (wt : aux_sym_10314) (h0 : auxDef_6) (aux_sym_7426 : AuxNs893.auxDef_9242) (al : schemeFinrankDef_2 8) (h_step_52678 : complexDistDef_10 8) :
    AuxNs893.auxDef_13760 :=
  aux_lem_32693 G l b.aux_sym_1388 wt h0 (fun g M lv => ⟨_, _, (aux_sym_7426 g M (lv.mono (by norm_num) le_rfl)).good⟩) al h_step_52678 (aux_lem_26770 G l b aux_sym_7426) (aux_sym_7318 l)
end aux_sym_2832.aux_sym_7288
