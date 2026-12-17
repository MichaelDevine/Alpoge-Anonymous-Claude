import Proofs.General.AuxExistsLemmas
import Proofs.General.AuxLemmas1134
import Proofs.Computability.LogComputable3
import Proofs.NumberField.NumberFieldComplexLogLe
import Proofs.Kaehler.KaehlerMvpolyPoly
import Proofs.NumberField.NumberFieldDerivationKaehlerEqZero3
import Proofs.Derivation.DerivationMatrixDet43
import Proofs.IntermediateField.IntermediateFieldIdealAlgHom
import Proofs.General.AuxLemmas963

namespace aux_sym_5167.AuxNs5782

open V.aux_sym_956

theorem aux_decl_761 : AuxNs5342 AuxNs890.auxDef_9936 := fun g P T m f a b c d e i j k l F _ _ y s =>
  (AuxNs671.aux_decl_426.2.2.2.1 g P T m f ⟨⟨a, b, c, d⟩, e, i⟩ ⟨j, k⟩ l F y s).imp_right fun h => by simpa using h

theorem aux_decl_239 : AuxNs255 := of_log_lem_3 (aux_decl_761.mono AuxNs671.aux_le_lem_603) aux_lem_28101
  aux_lem_19259 aux_lem_22658 aux_lem_9249

theorem aux_lem_9952 : numberFieldRingHomDef_3 :=
  aux_lem_20840 aux_lem_2389 aux_lem_19259 aux_lem_22658

theorem aux_lem_1618 : intermediateFieldNumberFieldMvpolyDef_22 := aux_lem_27514 AuxNs5459.aux_sym_6796 aux_lem_9952

theorem explicitHeightSearch : numberFieldPolyFinrankDef_54 :=
  aux_lem_5706 aux_lem_18667 aux_lem_2944 aux_lem_20140 aux_lem_12154 aux_decl_239 aux_lem_9952 aux_lem_1618

end aux_sym_5167.AuxNs5782
