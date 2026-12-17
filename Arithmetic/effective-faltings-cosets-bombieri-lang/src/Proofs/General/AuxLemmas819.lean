import Proofs.General.AuxLemmas800
import Proofs.IntermediateField.IntermediateFieldMvpoly2
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyLe15
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq29
import Proofs.General.AuxLemmas832
import Proofs.NumberField.NumberFieldPlaceMvpolyLe40
import Proofs.NumberField.NumberFieldPlaceMvpoly103
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace60
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEq26
import Proofs.Derivation.DerivationMvpolySubmoduleLe3
import Proofs.NumberField.NumberFieldPlaceMvpolyLe45
import Proofs.NumberField.NumberFieldPlaceValuationNeZero
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq26
import Proofs.General.AuxLemmas730
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly74
import Proofs.Scheme.SchemeIntermediateFieldNumberField33

namespace aux_sym_5167.AuxNs2305.AuxNs3294

open AuxNs3019.AuxNs3294

theorem aux_lem_28981 : numberFieldMvpolyDef_15 := aux_lem_26323 aux_sym_1024 aux_lem_20777

theorem aux_sym_4612 : auxDef_9075 := aux_lem_15018 aux_lem_1815

theorem aux_lem_11977 : numberFieldMvpolyFinrankDef_107 :=
  aux_lem_31137 aux_lem_28981 (aux_lem_6721 aux_sym_4612)
    (aux_lem_23237 aux_sym_4612 (aux_lem_21311 aux_sym_4612)) aux_sym_5990

theorem aux_lem_2994 : numberFieldMvpolyFinrankDef_75 :=
  aux_lem_6738 aux_lem_28981 (aux_lem_6721 aux_sym_4612) (aux_lem_21311 aux_sym_4612) aux_sym_5990

theorem aux_lem_8723 : numberFieldMvpolyAevalDef_6 := aux_lem_24655 aux_lem_28981

end aux_sym_5167.AuxNs2305.AuxNs3294

namespace AuxNs4536

open AuxNs3019.AuxNs3294

theorem aux_lem_11977 : AuxNs4536.numberFieldMvpolyFinrankDef_107 :=
  AuxNs4536.aux_lem_31137 aux_lem_7870 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) aux_sym_7210
    aux_sym_5167.AuxNs2305.AuxNs3294.aux_lem_8723 aux_sym_5167.AuxNs2305.AuxNs3294.aux_lem_11977

theorem aux_lem_2994 : AuxNs4536.numberFieldMvpolyFinrankDef_75 :=
  AuxNs4536.aux_lem_6738 aux_lem_7870 aux_lem_7287 (aux_lem_17972 aux_lem_6969 aux_lem_10235 aux_lem_27542) aux_sym_7210
    aux_sym_5167.AuxNs2305.AuxNs3294.aux_lem_8723 aux_sym_5167.AuxNs2305.AuxNs3294.aux_lem_2994

end AuxNs4536
