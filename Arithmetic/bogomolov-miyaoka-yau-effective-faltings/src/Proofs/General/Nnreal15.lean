import Proofs.Valuation.ValuationMatrixSubmoduleLe2
import Proofs.General.AuxModule77

noncomputable section

namespace aux_sym_5167.AuxNs6225.Loc

open Module AuxNs6291 Val
open scoped NNReal Classical

theorem aux_lem_18124 : AuxNs210 → auxDef_5254 := fun T =>
have h_step_55026 : valuationMatrixDetDef := aux_lem_16905
  have aux_sym_9457 : AuxNs226 := aux_lem_6626 T.val.pole h_step_55026
  have h_step_14146 : valuationSubmoduleLinearMapDef_2 := aux_lem_7308 T.aux_sym_6199.fld_761
  have h_step_854 : valuationMatrixDetDef_5 := aux_lem_24881
  have h_step_5160 : valuationMatrixDetDef_3 := aux_lem_17846 T.aux_sym_6199.fld_761 h_step_14146 h_step_854
  have avoid : auxDef_8943 := AuxNs4316
  have aux_sym_10588 : AuxNs4600 := aux_lem_13435 T
  have ideal : AuxNs58 := aux_decl_849 T
  have mean : AuxNs4953 := aux_lem_9026 T ideal
  have aux_sym_3186 : AuxNs5498 := aux_lem_15191 T ideal
  have aux_sym_1508 : aux_sym_1806 := aux_lem_22256 T ideal
  have h_step_30243 : auxDef_8954 := aux_lem_9618 T
  have h_step_17962 : auxDef_4240 := aux_lem_31113 T aux_sym_10588 ideal aux_sym_1508 h_step_30243
  have h_step_44358 : finsetDef_447 := aux_lem_19872 T
  have h_step_11999 : auxDef_9311 := aux_lem_8608 T
  have h_step_32389 : auxDef_2127 := aux_lem_1054 T h_step_44358 h_step_11999
  have aux_sym_10879 : AuxNs4599 := aux_lem_22033 T h_step_44358 h_step_11999 h_step_32389
  have exact : AuxNs124 := aux_lem_19387 T aux_sym_10588 ideal mean aux_sym_10879
  have h_step_8577 : auxDef_3324 := aux_lem_1999 T
  have h_step_24256 : auxDef_13754 := aux_lem_4214 T.loc.skel
  have h_step_2812 : finsetDef_326 := aux_lem_22220 T h_step_24256
  have short : AuxNs1833 := aux_lem_1935 T h_step_8577 h_step_2812
  have h_step_26899 : algHomFinsetDef_7 := aux_lem_30517 T ideal mean
  have h_step_454 : finsetDef_60 := aux_lem_28532 T
  have h_step_44901 : algHomFinsetDef_2 := aux_lem_1731 T aux_sym_10588 h_step_26899 h_step_454
  have h_step_31178 : auxDef_1427 := aux_lem_18406 T aux_sym_10588 ideal
  have aux_sym_6634 : auxDef_6577 := aux_lem_12711 T aux_sym_10588 ideal aux_sym_3186 h_step_31178
  have combine : finsetDef_43 := aux_lem_2737 T avoid aux_sym_10588 ideal h_step_17962 aux_sym_10879
  have pick : AuxNs1492 := aux_lem_23358 T aux_sym_10588 h_step_17962 combine
  have solve : auxDef_46 := aux_sym_8441 T aux_sym_10588 ideal aux_sym_6634
  have aux_sym_6721 : algHomDef_75 := aux_lem_14976 T aux_sym_10588 ideal
  have span : Span := aux_lem_31277 T aux_sym_10588 ideal pick solve aux_sym_6721
  have h_step_9868 : auxDef_2690 := aux_lem_2568 T aux_sym_10588 ideal mean exact
  have aux_sym_6019 : auxDef_3221 := aux_lem_9561 T h_step_14146 aux_sym_10588 mean
  have h_step_15490 : auxDef_9735 := aux_lem_15112 T
  have h_step_25943 : linearMapExpFinsetDef := aux_lem_6160 T aux_sym_9457 h_step_5160 aux_sym_6019 h_step_15490
  have scale : AuxStruct286 := aux_decl_797 T h_step_15490
  have colon : auxDef_110 := aux_lem_7766
  have wide : linearMapExpFinsetDef_2 := aux_lem_16663 T aux_sym_10879 h_step_44901 h_step_25943
  ⟨T.val.aux_sym_5589, h_step_15490, aux_lem_9850 T h_step_15490 wide, aux_lem_27622 T h_step_55026 aux_sym_10588 (aux_sym_5298 T aux_sym_10588 ideal mean exact)
    short span h_step_9868 h_step_15490 scale colon wide⟩

end aux_sym_5167.AuxNs6225.Loc
