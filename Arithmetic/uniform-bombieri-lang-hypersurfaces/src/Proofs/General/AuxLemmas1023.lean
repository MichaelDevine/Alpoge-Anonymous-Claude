import Proofs.General.AuxLemmas1022
import Proofs.General.AuxLemmas1020
import Proofs.IntermediateField.IntermediateFieldMvpolyLocalization8
import Proofs.MvPolynomial.MvpolyRingHomAlgHom41
import Proofs.MvPolynomial.MvpolyCardAeval2
import Proofs.MvPolynomial.MvpolyMatrixLinearMap9
import Proofs.IntermediateField.IntermediateFieldRingHom
import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom38
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal30
import Proofs.IntermediateField.IntermediateFieldMvpolyIdealIff8
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff10
set_option autoImplicit false
namespace AuxNs2186.AuxNs1674
open AuxNs2186.Top
theorem aux_lem_22407 : AuxNs2186.S.mvpolyFinrankCardDef := AuxNs2186.AuxNs5387.S.aux_sym_7930
theorem aux_lem_27850 : AuxNs2186.S.auxDef_388 := AuxNs2186.AuxNs5387.S.aux_sym_369 aux_lem_22407 aux_lem_1982
theorem aux_lem_33253 : AuxNs2186.S.mvpolyCardEvalDef := AuxNs2186.AuxNs4817.S.aux_sym_6154 aux_lem_27850
theorem aux_lem_5458 : AuxNs2186.S.mvpolyIdealOptionDef_3 := AuxNs2186.AuxNs1759.S.aux_sym_6970 aux_lem_27850
theorem aux_lem_2615 : AuxNs2186.S.mvpolyAlgHomOptionDef_2 := AuxNs2186.AuxNs5892.S.aux_sym_5510 aux_lem_5458 aux_sym_9017.Top.aux_lem_1220 aux_sym_9017.Top.aux_lem_4010 aux_sym_9017.Top.aux_lem_6348
theorem aux_lem_29805 : AuxNs2186.S.optionSumDef_3 := AuxNs2186.AuxNs2661.S.aux_sym_6146 aux_sym_9017.Top.aux_lem_26760 aux_sym_9017.Top.aux_lem_4010 aux_sym_9017.Top.aux_lem_11357 aux_sym_9017.Top.aux_lem_6469 aux_sym_9017.Top.aux_lem_33360
theorem aux_lem_28393 : AuxNs2186.S.mvpolyOptionAevalDef_6 := AuxNs2186.AuxNs5082.S.aux_sym_7711 aux_lem_29805 aux_sym_9017.Top.aux_lem_11243 aux_sym_9017.Top.aux_lem_7714
theorem aux_lem_3675 : AuxNs2186.S.aux_sym_6951 := AuxNs2186.AuxNs5387.S.aux_sym_7758 aux_lem_33253 aux_lem_5458 aux_lem_2615 aux_lem_28393
theorem aux_lem_27699 : AuxNs2186.S.TM := AuxNs2186.AuxNs2661.S.aux_decl_176 aux_lem_33253 aux_lem_5458 aux_lem_2615 aux_sym_9017.Top.aux_lem_1220
theorem aux_lem_3185 : AuxNs2186.S.aux_sym_9859 := AuxNs2186.AuxNs2453.S.aux_sym_1530 aux_sym_9017.Top.aux_lem_15181
theorem aux_lem_6431 : AuxNs2186.AuxNs6091.AuxNs6373 := aux_lem_27699 aux_lem_10053 aux_sym_9017.Top.aux_lem_200.2 aux_lem_3675
theorem aux_lem_28484 : AuxNs2186.AuxNs6091.derivationMatrixFinrankDef := aux_lem_3185 aux_lem_10053 aux_lem_6431
end AuxNs2186.AuxNs1674
