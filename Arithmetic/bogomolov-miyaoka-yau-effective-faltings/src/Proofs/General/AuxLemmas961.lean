import Proofs.General.AuxLemmas681
import Proofs.Finrank.FinrankLog
import Proofs.General.AuxLemmas926
import Proofs.General.AuxLemmas803
import Proofs.NumberField.NumberFieldFinrankLt
import Proofs.NumberField.NumberFieldPlaceFinrank5
import Proofs.NumberField.NumberFieldPlaceProd

namespace aux_sym_5167.Flat
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

theorem aux_lem_12395 (ring : auxDef_5163) (aux_sym_654 : numberFieldDef_59) (frame : numberFieldFinrankDef_87) : auxDef_7103 :=
  aux_lem_1327 ring aux_sym_654 frame
    (aux_lem_1792 aux_lem_23651 aux_lem_12770 aux_lem_20298 aux_lem_6038) aux_lem_21790
    aux_sym_388.aux_sym_6199 aux_sym_388.aux_sym_7389

theorem aux_lem_21650 (aux_sym_2185 : auxDef_7103) (h : AuxStruct58) (s : AuxNs21.AuxNs5867) :
    SlopeTwoWithInternal AuxNs21.auxDef_3057 (aux_sym_10058.AuxNs21.auxDef_5922 2) ∧ SlopeTwoExplicitInternal :=
  have named := AuxNs21.aux_lem_30548 h s aux_lem_26868 aux_lem_30585 aux_lem_1296 (B := auxDef_4753 2) (by decide)
    fun a ha => aux_sym_2185 2 a two_pos ha
  ⟨named, AuxNs21.aux_lem_3468 named⟩

end aux_sym_5167.Flat
