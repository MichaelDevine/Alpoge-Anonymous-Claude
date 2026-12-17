import Proofs.General.AuxLemmas472
import Proofs.Weierstrass.WeierstrassMvpolyPoly
import Proofs.Weierstrass.WeierstrassMvpolyPolyNeZero
import Proofs.Scheme.SchemeWeierstrassNumberFieldEq
import Proofs.Weierstrass.WeierstrassDerivationMvpoly3
import Proofs.Weierstrass.WeierstrassIntermediateFieldMvpoly
import Proofs.NumberField.NumberFieldFinrankLinIndepExists
import Proofs.Scheme.SchemeNumberFieldRingHom3
import Proofs.Scheme.SchemeSheafNumberFieldEq2
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField2
import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationEq4

namespace aux_sym_5167.AuxNs2305.AuxNs3063
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.Dual aux_sym_5167.AuxNs2305.AuxNs2522

theorem aux_lem_21726 : auxDef_4626 fun g n d => ack 28 (g + n + d + 5) :=
  aux_lem_24596 aux_sym_3497 aux_sym_6498 aux_sym_512 aux_sym_9273 aux_sym_3304 aux_lem_461 aux_sym_2119 aux_sym_10477 aux_sym_3599 small _ _ _ _ _ _
    aux_sym_11008 (fun g n => ⟨aux_sym_1705 g n, (((by decide : Even 8).mul_right _).mul_right _), dvd_mul_left _ _⟩)
    aux_lem_17591 aux_lem_30939 fun g n d => ⟨aux_le_lem_4890 g n d, le_rfl⟩

theorem aux_lem_6905 : numberFieldFinrankAlgHomDef_27 :=
  aux_lem_13666 aux_lem_24929 aux_lem_23569 aux_lem_10229

theorem stableNeronHeightWith_ack : numberFieldRingHomAlgHomDef_22 fun g n d => ack 28 (g + n + d + 5) :=
  (aux_lem_18716 aux_sym_6453 aux_lem_6905 _ aux_lem_21726).1

theorem aux_lem_5147 : finrankDef_11 fun g n d => ack 28 (g + n + d + 5) :=
  (aux_lem_18716 aux_sym_6453 aux_lem_6905 _ aux_lem_21726).2

theorem aux_lem_21381 : intermediateFieldNumberFieldAlgHomDef := aux_lem_23694 aux_sym_6498 aux_sym_8637 aux_sym_3599 small _ _ aux_sym_11008

theorem aux_lem_1300 : AuxNs6221 :=
  aux_lem_19820 aux_sym_6498 aux_sym_512 aux_sym_3304 aux_sym_3599 small (aux_lem_30919 aux_sym_7109 aux_sym_2426 aux_sym_6498 aux_sym_9273 aux_sym_6226)
    aux_lem_6905 _ _ _ aux_sym_11008 aux_lem_5147

theorem aux_lem_17135 : intermediateFieldNumberFieldRingHomDef_6 :=
  aux_lem_24167 aux_lem_10180 aux_lem_32474 aux_lem_17192 aux_lem_8475 aux_lem_16139 aux_lem_22522 aux_lem_32710

end aux_sym_5167.AuxNs2305.AuxNs3063
