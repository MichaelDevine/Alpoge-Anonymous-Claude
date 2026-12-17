module

public import Proofs.General.AuxLemmas1404
public import Proofs.WittVector.WittMatrixZmod23

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_10207.AuxNs2450

theorem aux_lem_2467 (h_step_6512 : auxDef_5487) (gram : AuxNs3135) (sub : AuxNs6850) (h_step_36330 : AuxNs5594)
    (aux_sym_8355 : AuxNs5140) (h_step_47687 : AuxNs1611) (one : AuxNs3195) : matrixZmodDef_32 :=
  fun lim => one lim h_step_6512 sub gram h_step_36330 aux_sym_8355 h_step_47687

theorem aux_lem_16474 (h_step_6512 : auxDef_5487) (gram : AuxNs3135) (sub : AuxNs6850) (normal : AuxNs4754) (h_step_36330 : AuxNs5594)
    (aux_sym_8355 : AuxNs5140) (h_step_47687 : AuxNs1611) (one : AuxNs3195) (unit : AuxNs3209)
    (h_step_33757 : AuxNs5759) (aux_sym_4519 : AuxNs3212) : auxDef_7281 :=
  aux_lem_7338 h_step_6512 gram sub normal h_step_36330 aux_sym_8355
    (aux_lem_2467 h_step_6512 gram sub h_step_36330 aux_sym_8355 h_step_47687 one) unit h_step_33757 aux_sym_4519

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
