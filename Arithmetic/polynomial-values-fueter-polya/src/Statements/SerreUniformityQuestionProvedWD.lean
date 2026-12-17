import Statements.SerreUniformityQuestion
import Proofs.General.AuxLemmas1244

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem AuxNs772.aux_eq_lem_11606 : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.SerreUniformityRatAboveInternal := rfl

theorem AuxNs772.aux_sym_1626 : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @serreUniformityRatAbove) :=
  congrFun AuxNs772.aux_eq_lem_11606 (2 ^ 2 ^ 161)

theorem AuxNs772.aux_sym_8590 : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := AuxNs772.aux_sym_1626.mpr @serreUniformityRatAbove
