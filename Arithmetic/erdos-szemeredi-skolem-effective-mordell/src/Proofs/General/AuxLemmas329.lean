module
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe19
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace11
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe18
public import Proofs.NumberField.NumberFieldFinrankRingHomEq
public import Proofs.NumberField.NumberFieldMvpolyFinrank44
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq4
public import Proofs.WittVector.WittMvpolyPolyEq9
public import Proofs.NumberField.NumberFieldMvpolyPolyLe20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq2
public import Proofs.NumberField.NumberFieldPlaceMvpolyMem3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq8
public import Proofs.MvPolynomial.MvpolyMatrixDet8
public import Proofs.MvPolynomial.MvpolySubmodulePrimeLe9
public import Proofs.MvPolynomial.MvpolyPolyAlgHomEq12
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceMem
public import Proofs.WittVector.WittMvpolyPolyEq12
public import Proofs.WittVector.WittPolyMatrix
public import Proofs.WittVector.WittMvpolyPoly37
public import Proofs.Matrix.MatrixPrimeLog
public import Proofs.NumberField.NumberFieldPlacePolyEq3
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq20
public import Proofs.NumberField.NumberFieldValuationMvpolyLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq10
public import Proofs.WittVector.WittMvpolyPolyEq22
public import Proofs.MvPolynomial.MvpolyFinset
public import Proofs.Derivation.DerivationMvpolyMatrix22
public import Proofs.WittVector.WittMvpolyPolyEq21
public import Proofs.WittVector.WittMvpolyPolyEq3
public import Proofs.WittVector.WittIntermediateFieldNumberField7
public import Proofs.Derivation.DerivationMvpolyPolyEq10
public import Proofs.Derivation.DerivationMvpolySubmodule4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq25
public import Proofs.NumberField.NumberFieldMvpolyFinrank56
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyMem
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMap11
public import Proofs.MvPolynomial.MvpolySubmoduleLinearMapLe
public import Proofs.NumberField.NumberFieldMvpolyFinrankEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

theorem aux_lem_8639 : mvpolyPrimeAevalDef_4 :=
  aux_lem_33351 aux_lem_25058 aux_lem_29074
    aux_lem_24417

theorem aux_lem_11756 : primeCoeffSumDef :=
  aux_lem_10452 aux_lem_8639

theorem aux_lem_32884 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28) : primeEvalDef_4 :=
  aux_lem_21786 hC aux_lem_11756 aux_lem_9283

theorem aux_lem_13517 : wittPolyPrimeDef := aux_lem_26921 aux_lem_16838

theorem aux_lem_17325 : primeDef_92 := aux_lem_3933 aux_lem_11255

theorem aux_lem_31503 : primeCoeffAevalDef :=
  aux_lem_5556 aux_lem_11255 aux_lem_13517

theorem aux_lem_19325 : intermediateFieldNumberFieldFinrankDef_13 :=
  aux_lem_1306 aux_lem_11099
    (aux_lem_20116 aux_lem_17402 aux_lem_30484
      aux_lem_31161 aux_lem_11075 aux_lem_19806)
    (aux_lem_10808 aux_lem_13009 aux_lem_29543)
    (aux_lem_9124 aux_lem_29543)
    (aux_lem_3954 aux_lem_18833 aux_lem_22187
      aux_lem_30850 aux_lem_11075 aux_lem_19806)
    (aux_lem_14870 aux_lem_13009 aux_lem_29543)
    (aux_lem_19800 aux_lem_29543) aux_lem_7761
    (aux_lem_9851 aux_lem_29543) aux_lem_1051 aux_lem_17935

theorem aux_lem_8094 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28) : auxDef_14090 :=
  aux_lem_25947 (aux_lem_32884 hC) aux_lem_12939 aux_lem_13517
    aux_lem_17325 aux_lem_31503 aux_lem_26526
    aux_lem_32322 aux_lem_19325 aux_lem_4852
    aux_lem_11099

theorem aux_lem_18470 (hC : aux_sym_5167.aux_sym_10678.Core.cardDef_28) (hθ : auxDef_7227) :
    auxDef_13178 :=
  aux_lem_32907 hθ (aux_lem_8094 hC) aux_lem_23539
    aux_lem_7963

end aux_sym_5167.aux_sym_6953
