import Statements.SerreUniformityQuestion
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank9

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem AuxNs5413.aux_eq_lem_11606 : @SerreUniformityQuestion.StrongUniformity = @_root_.StrongUniformityInternal := rfl

theorem AuxNs5413.aux_sym_1626 : SerreUniformityQuestion.StrongUniformity = (type_of% @strongUniformity) :=
  AuxNs5413.aux_eq_lem_11606

theorem AuxNs5413.aux_sym_8590 : SerreUniformityQuestion.StrongUniformity := AuxNs5413.aux_sym_1626.mpr @strongUniformity
