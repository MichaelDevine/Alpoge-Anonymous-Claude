import Proofs.General.AuxLemmas1556
import Proofs.Convex.ConvexMatrixLinearMapEq4
import Proofs.Matrix.MatrixDetTraceNeZero12
import Proofs.Matrix.MatrixSubalgebraComplex4
import Proofs.Matrix.MatrixLinearMapSubalgebraEq
import Proofs.Matrix.MatrixDetComplex84
import Proofs.Matrix.MatrixComplexNormEq8
import Proofs.MvPolynomial.MvpolyPolyMatrixLe16
import Proofs.MvPolynomial.MvpolyMatrixComplex104
import Proofs.Matrix.MatrixTraceSubmoduleEq19
import Proofs.MvPolynomial.MvpolyMatrixSubmodule64
import Proofs.MvPolynomial.MvpolyMatrixLinearMap20
import Proofs.Matrix.MatrixEventuallyFilterLe
import Proofs.IntermediateField.IntermediateFieldMvpolyComplexLe4
import Proofs.General.AuxLemmas1595

set_option autoImplicit false
namespace aux_sym_4729.AuxNs475.AuxNs366
open AuxNs3604 AuxNs3530
variable (o : AuxNs372)
include o
theorem aux_sym_10015 : auxDef_13267 := AuxNs6908.aux_sym_10015 (aux_lem_9878 o) (aux_lem_6423 o)
theorem mid : auxDef_9717 := AuxNs6908.mid (aux_lem_9878 o) (aux_lem_6423 o) (aux_lem_5991 o) (aux_lem_23336 o)
theorem aux_lem_27734 : auxDef_12761 := AuxNs5833.aux_lem_27734 (aux_lem_5910 o) (aux_sym_10015 o) (mid o)
theorem top : AuxNs475.auxDef_6280 :=
  have k := AuxNs2754.aux_sym_5336 (aux_lem_26233 o) (aux_lem_3175 o)
  AuxNs475.AuxNs6027.top (aux_lem_27324 o) aux_decl_164 AuxNs2454.aux_sym_6938
    (AuxNs2151.lift (aux_lem_27324 o) (aux_lem_10511 o) (aux_lem_1599 o) fun D => ⟨(aux_lem_3175 o D).2.2.1, (aux_lem_3175 o D).1⟩) aux_sym_3254.aux_sym_3790
    (aux_sym_9386.aux_lem_440 ⟨aux_lem_28377 o, aux_lem_10535 o, aux_sym_6671.N.MatrixComplexNs6.aux_lem_21744, aux_lem_27324 o⟩)
    (AuxNs1197.aux_sym_1032 k AuxNs2754.aux_decl_399 (AuxNs2754.aux_decl_152 k (aux_lem_27734 o)) (AuxNs3513.aux_decl_94 (aux_lem_27734 o) k AuxNs2754.aux_decl_399)) aux_sym_10543 aux_sym_2606
    (MvpolyPolyNs52.aux_lem_17840 (aux_lem_24715 o) (aux_lem_16239 o) (aux_lem_23241 o) AuxNs3513.aux_sym_10830)
theorem aux_lem_2769 (a : auxDef_3169) : AuxNs2861 := Nonempty.elim (aux_lem_9421 o) fun S =>
  F.aux_sym_1183.aux_lem_18657 (F.AuxNs366.aux_sym_251 o) (F.AuxNs366.aux_sym_53 o) (F.AuxNs1994.aux_lem_11233 (aux_lem_32349 o) (F.AuxNs366.aux_decl_148 o)) (F.AuxNs366.aux_sym_5355 o) ⟨S, F.AuxNs366.aux_sym_822 o S⟩
    (AuxNs3530.aux_lem_27347 (top o) AuxNs755.aux_lem_16123 a (aux_lem_27734 o) (AuxNs5833.aux_lem_29097 (aux_lem_9656 o) (aux_lem_21355 o)
      (aux_lem_7553 o) (aux_lem_21001 o) (aux_lem_21662 o) (aux_lem_14610 o) (aux_lem_24784 o)
      (aux_lem_27734 o)) (F.AuxNs366.aux_sym_152 o) (aux_lem_1895 o))
end aux_sym_4729.AuxNs475.AuxNs366
