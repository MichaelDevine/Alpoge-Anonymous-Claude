import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq57
import Proofs.MvPolynomial.MvpolyMatrixComplex77
import Proofs.NumberField.NumberFieldMvpolyMatrix129
import Proofs.MvPolynomial.MvpolyPolyMatrixLt5
import Proofs.Matrix.MatrixComplexEventuallyLe
import Proofs.MvPolynomial.MvpolyPolyIdeal55
import Proofs.Matrix.MatrixDetLinearMap18
import Proofs.MvPolynomial.MvpolyPolyIdealNeZero11
import Proofs.Matrix.MatrixComplexFilterLt2
import Proofs.Polynomial.PolySubmoduleIdealNeZero2
import Proofs.Matrix.MatrixSubmoduleNorm
import Proofs.Norm.NormSum
import Proofs.NumberField.NumberFieldValuationMvpolyMem4
import Proofs.Matrix.MatrixDetLinearMapLe4
import Proofs.MvPolynomial.MvpolyPolyMatrixLe12
import Proofs.Matrix.MatrixComplexFilter19
import Proofs.MvPolynomial.MvpolyPolyIdealEqZero5
import Proofs.MvPolynomial.MvpolyMatrixDetLe41
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq12
import Proofs.MvPolynomial.MvpolyMatrixDet209

set_option autoImplicit false
namespace aux_sym_6671.Z.AuxNs366
variable (cn : aux_sym_10665.auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_6249 : aux_sym_10665.aux_sym_4547)
include cn aux_sym_1771 aux_sym_6249

theorem low : auxDef_9967 := aux_sym_9554.low aux_sym_6249 PolySubmoduleNs.aux_lem_24522 aux_sym_1771 L.aux_lem_11768 cn
theorem aux_lem_9457 : H.complexNormExpDef_22 := aux_sym_9554.aux_lem_5261 (low cn aux_sym_1771 aux_sym_6249) (aux_sym_4567.aux_sym_376 cn)
theorem aux_sym_242 (aux_sym_546 : H.auxDef_8329) : H.auxDef_5346 := aux_sym_4567.aux_lem_23482 L.aux_lem_8125 aux_sym_546 (aux_sym_4567.aux_sym_376 cn) (aux_lem_9457 cn aux_sym_1771 aux_sym_6249)
theorem aux_decl_53 (aux_sym_546 : H.auxDef_8329) (aux_sym_5355 : aux_sym_298.auxDef_229) (aux_sym_3870 : aux_sym_298.complexDef_385) (h_step_5116 : aux_sym_10665.subalgebraComplexDef_3) (aux_sym_3953 : G.complexAnalyticDef_7) (aux_sym_866 : G.complexDistDef) (aux_sym_3354 : aux_sym_5475) (hk : aux_sym_2902.aux_sym_7685) (pc : aux_sym_2902.aux_sym_5976)
    (h_step_41160 : aux_sym_2832.aux_sym_7288.intermediateFieldDerivationMatrixDef_3) (h0 : aux_sym_2832.aux_sym_7288.auxDef_6) (lim : aux_sym_2832.AuxNs5132) (aux_sym_1335 : aux_sym_2832.aux_sym_5475.complexDef_17) (p1 : aux_sym_9078.F.aux_sym_918) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (t1 : aux_sym_9078.aux_sym_2976)
    (ci : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_5) (dq : aux_sym_9078.aux_sym_6091.aux_sym_8132) (aux_sym_5212 : aux_sym_9078.aux_sym_6091.auxDef_3853) (aux_sym_6495 : aux_sym_9078.aux_sym_6091.auxDef_2625) (f1 : aux_sym_2859.aux_sym_5369) (aux_sym_2616 : aux_sym_2859.aux_sym_10335) (S : aux_sym_10109) : H.aux_sym_7072 S :=
  have aux_sym_5807 := AuxNs34.aux_sym_5807 cn aux_sym_1771 aux_sym_1524 A.aux_lem_14740 (AuxNs34.aux_sym_7594 hk pc)
  aux_sym_1601.aux_lem_12892 lim h0 dq aux_sym_2616 (aux_sym_3900.aux_lem_5274 h_step_41160 aux_sym_2832.aux_sym_7288.K.aux_lem_26566 h0 p1 A.aux_decl_349 A.aux_lem_27601 A.aux_lem_28125 A.aux_sym_6495)
    (aux_sym_360.aux_lem_21445 aux_sym_6867.aux_sym_2774 aux_sym_6867.aux_sym_7368 A.aux_decl_349 aux_sym_1771 aux_sym_5355 cn h_step_5116 L.aux_lem_8125 aux_sym_1335 (aux_sym_4567.aux_sym_199 cn aux_sym_1771) aux_sym_4567.aux_sym_7148 (aux_sym_6867.aux_decl_19 cn aux_sym_4567.mid aux_sym_4567.aux_sym_7148)
      (aux_sym_9554.aux_sym_525 (aux_lem_9457 cn aux_sym_1771 aux_sym_6249) cn) (aux_sym_6867.aux_sym_7230 (aux_sym_242 cn aux_sym_1771 aux_sym_6249 aux_sym_546) (aux_sym_9554.aux_sym_2255 (low cn aux_sym_1771 aux_sym_6249) (aux_lem_9457 cn aux_sym_1771 aux_sym_6249) aux_sym_4567.aux_sym_7148 aux_sym_3870 aux_sym_5355 cn))
      (AuxNs34.aux_sym_7063 aux_sym_5355 ci) (MvpolyPolyNs42.aux_sym_5929 t1 L.aux_lem_6194 L.aux_lem_11768 aux_sym_3953 aux_sym_866 aux_sym_3354) AuxNs34.aux_sym_7976 aux_sym_5807)
    aux_sym_5807 (AuxNs34.aux_sym_4978 f1 aux_sym_5212 aux_sym_6495 A.aux_lem_2220 (AuxNs34.aux_sym_7594 hk pc) (AuxNs34.aux_sym_2410 cn aux_sym_1771 A.den A.aux_sym_8639)) S

end aux_sym_6671.Z.AuxNs366
