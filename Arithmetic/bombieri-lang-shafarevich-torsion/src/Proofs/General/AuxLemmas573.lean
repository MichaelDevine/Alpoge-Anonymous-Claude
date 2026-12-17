import Proofs.General.AuxLemmas542
import Proofs.General.AuxDefs4

namespace aux_sym_7646

theorem aux_lem_26824 : aux_sym_4033.aux_decl_673 ∧ derivationAlgHomSubalgebraDef_2 :=
  have z := aux_sym_4033.aux_lem_25859
  have y := aux_sym_4033.aux_lem_4964
  have f := aux_sym_4033.aux_lem_20444
  have ev := y.aux_sym_1781 z.aux_sym_4316 z.aux_sym_1723 z.aux_sym_10591 z.aux_sym_8161 f.aux_sym_7306
  have be := y.below z.aux_sym_8483 z.aux_sym_8731 (y.aux_sym_1762 z.aux_sym_6648)
  ⟨⟨y.fld_2861 z.compactness, y.fld_997 z.aux_sym_8805,
    y.fld_156 z.aux_sym_8020 (y.reg z.evaluation f.aux_sym_7306) y.fld_1447, y.aux_sym_8051 z.aux_sym_5960 f.aux_sym_7306,
    y.fld_877 z.aux_sym_5028 z.aux_sym_1015 ev (y.fld_2664 z.aux_sym_5244) be y.aux_sym_7596⟩,
    aux_lem_4964.fld_877 z.aux_sym_5028 z.aux_sym_1015 ev (aux_lem_4964.fld_2664 z.aux_sym_5244) be y.aux_sym_7596⟩

theorem aux_sym_6542 : AuxStruct3 := aux_lem_19968 aux_sym_4033.aux_lem_20444 aux_lem_26824.1 (aux_sym_4033.aux_sym_8701.aux_lem_24328 aux_sym_4033.aux_sym_8701.aux_lem_28469) aux_lem_26824.2 aux_lem_6384 aux_lem_20444 aux_lem_26214

end aux_sym_7646
