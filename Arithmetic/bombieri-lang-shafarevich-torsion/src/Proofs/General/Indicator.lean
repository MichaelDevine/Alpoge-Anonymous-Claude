import Proofs.NumberField.NumberFieldDistLog2
import Proofs.NumberField.NumberFieldDistLog
import Proofs.NumberField.NumberFieldNnreal6
import Proofs.NumberField.NumberFieldZmodDist

namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_5167.aux_sym_10058.AuxNs4887

theorem of_indicator_lem_2 (aux_sym_10018 : logDef_47) (h_step_9100 : AuxNs1575) (step : AuxNs1961) (extension : AuxNs1253)
    (invariant : auxDef_4979) (lipschitz : AuxNs5953) (indicator : AuxNs937) (h_step_29669 : logDef_59)
    (aux_sym_9525 : auxDef_13165) (aux_sym_6851 : nnrealDef_82) (aux_sym_7026 : auxDef_6971) (cross : nnrealDef_21)
    (h_step_26357 : auxDef_8580) (triangle : auxDef_13875) (index : auxDef_14207)
    (aux_sym_7923 : AuxNs6508) (height : AuxNs4232) (reduction : AuxNs5800) (aux_sym_5421 : logSumDef_8)
    (h_step_21140 : distNnrealSumDef) (level : sumDef_19) : auxDef_5014 := fun A =>
  { nonneg := by norm_num
    box := ⟨aux_sym_10018 A, h_step_9100 A, step A, extension A⟩
    twist := ⟨invariant A, lipschitz A, indicator A, h_step_29669 A, aux_sym_9525 A, aux_sym_6851 A, aux_sym_7026 A, cross A⟩
    len := ⟨h_step_26357 A, triangle A, index A⟩
    aux_sym_5632 := ⟨aux_sym_7923 A, @height A, @reduction A, @aux_sym_5421 A, @h_step_21140 A, @level A⟩ }

end aux_sym_5167.aux_sym_10058.AuxNs263
