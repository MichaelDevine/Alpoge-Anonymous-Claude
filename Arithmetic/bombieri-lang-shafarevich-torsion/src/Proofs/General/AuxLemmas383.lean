import Proofs.General.AuxLtLemmas
import Proofs.MvPolynomial.MvpolyMatrixSubmodule4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq
import Proofs.Derivation.DerivationMvpolyMatrix51
import Proofs.Matrix.MatrixDetSubmodule13
import Proofs.Matrix.MatrixSubmoduleIdeal
import Proofs.Measure.MeasureIntermediateFieldMvpoly3
import Proofs.NumberField.NumberFieldPlaceIdeal3
import Proofs.NumberField.NumberFieldPlaceIdealEq7
import Proofs.NumberField.NumberFieldValuationIdealEq2

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_8284 : measureNumberFieldMvpolyDef_2 :=
  aux_lem_8201 aux_lem_8948 aux_lem_4902
    aux_lem_17519 aux_lem_33345 aux_lem_3100
    aux_lem_23142

theorem aux_lem_5563 : numberFieldMvpolyMatrixDef_35 ∧ numberFieldMvpolyMatrixDef_14 :=
  aux_lem_31402 aux_lem_13739 aux_lem_8355
    aux_lem_22830 aux_lt_lem_708

theorem aux_lem_29794 : numberFieldMvpolyMatrixDef_35 := aux_lem_5563.1

theorem aux_lem_6104 : numberFieldMvpolyMatrixDef_53 :=
  aux_lem_1992 aux_lem_8284 aux_lem_5563.2

theorem aux_lem_15403 : numberFieldIdealLogDef_3 := aux_lem_2479 aux_lem_15389

theorem aux_lem_25472 : numberFieldMvpolyMatrixDef_32 :=
  aux_lem_20986 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
    aux_lem_22357 aux_lem_6104 aux_lem_29794

theorem aux_lem_30456 : intermediateFieldNumberFieldFinsetDef_2 :=
  aux_lem_32484 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
    aux_lem_22357 aux_lem_6104 aux_lem_29794 aux_lem_15403
    aux_lem_18381 aux_lem_21234 aux_lem_28467

theorem aux_lem_9141 : intermediateFieldNumberFieldFinsetDef :=
  aux_lem_1639 aux_lt_lem_1242.2 aux_lt_lem_1242.1 aux_lem_18856
    aux_lem_22357 aux_lem_6104 aux_lem_29794 aux_lem_15403
    aux_lem_18381 aux_lem_21234 aux_lem_28467

end aux_sym_5167.aux_sym_6953
