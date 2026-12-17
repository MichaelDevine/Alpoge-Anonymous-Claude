import Mathlib
import Proofs.MvPolynomial.MvpolyPolyRingHomNeZero
import Proofs.MvPolynomial.MvpolyPolyFinset4
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly81
import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq10
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

theorem aux_lem_8771 : aux_sym_8266.E.mvpolyCoeffSumDef_2 := aux_sym_8266.E.aux_lem_21856 aux_sym_8266.E.aux_lem_24062
theorem aux_lem_24552 : aux_sym_8266.E.mvpolyCoeffAevalDef_5 := aux_sym_8266.E.aux_lem_10949 aux_lem_8771
theorem aux_lem_6139 : aux_sym_8266.E.mvpolyAevalDef_44 := aux_sym_8266.E.aux_lem_20351 aux_lem_24552
theorem aux_lem_27170 : aux_sym_8266.E.mvpolyAevalDef_57 := aux_sym_8266.E.aux_lem_28084 aux_lem_24552
theorem aux_lem_7623 : aux_sym_8266.E.mvpolyDef_19 := aux_sym_8266.E.aux_lem_30192 aux_lem_6139
theorem aux_lem_24465 : aux_sym_8266.E.numberFieldDerivationMvpolyDef_4 := aux_sym_8266.E.aux_lem_2331 aux_lem_8771

end aux_sym_8266.E

namespace aux_sym_8266.X

theorem aux_lem_4171 : aux_sym_8266.X.numberFieldMvpolyPolyDef_3 := aux_sym_8266.X.aux_lem_23680 aux_sym_8266.E.aux_lem_24552

end aux_sym_8266.X
