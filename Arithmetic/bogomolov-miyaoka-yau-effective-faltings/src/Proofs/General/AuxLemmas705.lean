import Proofs.General.AuxLemmas695
import Proofs.Derivation.DerivationKaehlerLaurent
import Proofs.IntermediateField.IntermediateFieldPowerSeriesLaurentEqZero
import Proofs.Norm.ComplexNormFinsetEq
import Proofs.NumberField.NumberFieldPlaceKaehler
import Proofs.Scheme.SchemeNumberFieldKaehler2
import Proofs.LaurentSeries.LaurentRingHomAlgHomLe
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldLt
import Proofs.IntermediateField.IntermediateFieldFinrankSubmodule7
import Proofs.IntermediateField.IntermediateFieldPolyLaurentNeZero2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace72
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe10
import Proofs.NumberField.NumberFieldPlaceLaurentLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace80
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq13
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyMem10

namespace aux_sym_5167.AuxNs2369
open aux_sym_7962 AuxNs5212

theorem weilOfDiscs : auxDef_12521 :=
  have b := aux_sym_126.aux_sym_6007 AuxNs409.aux_sym_7389 aux_lem_2201
  have aux_sym_10313 := AuxNs6280 b (AuxNs4927 b) AuxNs3339 aux_lem_28130 aux_lem_17688
    (aux_lem_15363 (aux_lem_26303 aux_lem_15801))
  have aux_sym_8186 := aux_sym_126.aux_sym_7389.fld_2463 b
  aux_lem_8292
    (aux_lem_24608 b (AuxNs4114 aux_lem_293 (AuxNs660 aux_lem_293))
      (aux_decl_887.fld_768 aux_lem_293 b.powers b.chain)
      (aux_decl_887.fld_84 aux_lem_293 b.powers b.chain b.fld_907
        (aux_decl_887.fld_1981 aux_lem_293 b.powers b.chain b.fld_907))
      (aux_lem_3133 b (AuxNs5246.aux_lem_18482 AuxNs3968.AuxNs204.aux_decl_89) AuxNs5246.aux_lem_12260 AuxNs3697.AuxNs157.aux_sym_7389.clear aux_sym_10313))
    (aux_lem_30654 b (aux_lem_12553 b AuxNs5246.aux_lem_12260 aux_sym_10313)) (aux_lem_28028 b)
    (aux_lem_6754 b aux_sym_8186 (aux_sym_126.aux_sym_7389.fld_1904 b aux_sym_8186
      (aux_sym_126.aux_sym_7389.fld_1498 b (aux_sym_126.aux_sym_7389.fld_375 b) aux_sym_8186)) (aux_sym_126.aux_sym_7389.fld_2675 b))

theorem psiFibre : auxDef_1826 := aux_lem_18043 aux_lem_2201 AuxNs409.aux_sym_7389 aux_decl_780

end aux_sym_5167.AuxNs2369
