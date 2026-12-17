module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq10
public import Proofs.Weierstrass.WeierstrassNumberFieldMvpoly6
public import Proofs.Weierstrass.WeierstrassNumberFieldValuation9
public import Proofs.NumberField.NumberFieldValuationIdealLe
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace5
public import Proofs.Weierstrass.WeierstrassMatrixLinIndepIff
public import Proofs.Weierstrass.WeierstrassNumberFieldPlaceLe3
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace4
public import Proofs.General.AuxLemmas1052
public import Proofs.General.AuxLemmas1037
public import Proofs.Weierstrass.WeierstrassComplexAnalytic2
public import Proofs.Matrix.MatrixLinIndepLinearMapEq

@[expose] public section

namespace AuxNs3019

theorem aux_lem_26561 : weierstrassGaloisNumberFieldDef_2 :=
  aux_lem_31918 aux_lem_26604 aux_lem_2091
    aux_lem_30186

theorem aux_lem_26908 : numberFieldDef_194 :=
  aux_lem_27202
    (aux_lem_19876 aux_lem_12242 (aux_lem_29161 aux_sym_6140)
      (aux_lem_6794 aux_sym_6140))
    (aux_lem_26926 aux_lem_12242
      (aux_lem_29161 aux_sym_6140) AuxNs4284.aux_lem_31418)
    aux_lem_8091

end AuxNs3019
