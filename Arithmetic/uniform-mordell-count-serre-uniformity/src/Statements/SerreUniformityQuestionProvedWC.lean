import Statements.SerreUniformityQuestion
import Proofs.General.AuxLemmas1277

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem AuxNs2108.aux_eq_lem_11606 : @SerreUniformityQuestion.SerreUniformity = @_root_.SerreUniformityInternal := rfl

theorem AuxNs2108.aux_sym_1626 : SerreUniformityQuestion.SerreUniformity = (type_of% @serreUniformity) :=
  AuxNs2108.aux_eq_lem_11606

theorem AuxNs2108.aux_sym_8590 : SerreUniformityQuestion.SerreUniformity := AuxNs2108.aux_sym_1626.mpr @serreUniformity
