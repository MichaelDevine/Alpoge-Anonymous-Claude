import Proofs.General.AuxLemmas881
import Proofs.General.AuxLemmas763
import Proofs.General.AuxLemmas856
import Proofs.Derivation.DerivationMvpolyPolyMem2
import Proofs.NumberField.NumberFieldFinrank12
import Proofs.MvPolynomial.MvpolyAlgHomAeval2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly53
import Proofs.Derivation.DerivationMvpolyFinrankEq2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly95
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLe14
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly57
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly66

namespace AuxNs4536

open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs5844 AuxNs3019.AuxNs3294 aux_sym_5167.AuxNs2305.AuxNs3294

theorem aux_lem_79 (j : ℕ) (h : 2 < j := by norm_num) : intermediateFieldMvpolyOptionDef (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[j] vojtaConstInternal) :=
  aux_lem_2398 aux_lem_28981 (aux_lem_16641 aux_sym_1024 aux_lem_28981) _ _ (aux_sym_9103 2 j h) (aux_sym_6476 2)
    (aux_lem_13251 _ _ (aux_sym_9103 1 2) (aux_lem_23943 _ _ (aux_lem_22510 1))) (aux_lem_15731 _ _ (aux_sym_9103 1 2) (aux_sym_6476 1))

theorem aux_lem_6931 : intermediateFieldNumberFieldPlaceDef_4 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[8] vojtaConstInternal) :=
  aux_lem_16477 aux_lem_7870 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) aux_sym_7210 _ _ (aux_sym_9103 7 8)
    (aux_lem_79 7) aux_lem_15640

theorem aux_lem_11327 : intermediateFieldNumberFieldMvpolyDef_9 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[8] vojtaConstInternal) :=
  aux_lem_30868 aux_lem_7870 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) aux_sym_7210 aux_lem_8723
    aux_lem_4974 _ _ (aux_sym_9103 7 8) (aux_lem_79 7) aux_lem_23383.1

theorem aux_lem_9175 : intermediateFieldNumberFieldMvpolyDef_11 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[8] vojtaConstInternal) :=
  aux_lem_30313 aux_lem_7870 aux_lem_7287 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) aux_sym_7210
    aux_lem_8723 aux_lem_4974 _ _ (aux_sym_9103 7 8) (aux_lem_79 7) aux_lem_23383.2

theorem aux_lem_6456 : numberFieldMvpolyDef_18 := aux_lem_24693 additionLawsExist

end AuxNs4536

theorem aux_sym_5167.AuxNs2305.AuxNs3294.aux_lem_18791 :
    AuxNs3019.AuxNs3294.numberFieldMvpolyAlgHomDef_14 (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[7] aux_sym_5167.AuxNs5844.vojtaConstInternal) :=
  AuxNs3019.AuxNs3294.aux_lem_24149 _ _ (aux_sym_9103 6 7) cosetList_six_jumps
