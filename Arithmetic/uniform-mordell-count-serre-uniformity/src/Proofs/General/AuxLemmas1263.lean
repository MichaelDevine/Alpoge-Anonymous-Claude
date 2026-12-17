module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019

theorem aux_lem_18159 (h_step_54171 : AuxNs3409) (h_step_32577 : AuxNs6167) (hMod : matrixZmodPrimeDef_13)
    (h_step_48224 : subringComplexFinsetDef_2) (h_step_51550 : AuxNs1766) (h_step_15261 : submoduleRingHomComplexDef) (h_step_14858 : ringHomZmodPrimeDef_2)
    (h_step_24049 : auxDef_10491) (h_step_49220 : AuxNs3823) (h_step_18701 : AuxNs666)
    (h_step_34044 : auxDef_8213) (h_step_50425 : auxDef_7230) (h_step_54536 : AuxNs5305) (h_step_25942 : zmodPrimeLogDef_2)
    (h_step_24867 : matrixZmodPrimeDef_9) (h_step_51480 : zmodPrimeNormDef_2) (h_step_37907 : AuxNs2795)
    (h_step_13551 : auxDef_3505) (h_step_32991 : auxDef_4981) (h_step_18882 : auxDef_9897)
    (h_step_30949 : AuxNs6203) (h_step_32179 : weierstrassMultisetDef_2) (h_step_23787 : weierstrassNumberFieldPrimeDef_20) (h_step_6052 : weierstrassNumberFieldZmodDef)
    (h_step_26427 : weierstrassComplexDef_6) (h_step_12460 : weierstrassDef_73) :
    weierstrassNumberFieldFinrankDef_31 ∧ weierstrassNumberFieldFinrankDef_40 ∧ weierstrassNumberFieldFinrankDef_12 := by
  have h_step_54009 := h_step_51550 h_step_48224
  have h_step_24226 := h_step_49220 h_step_15261 h_step_14858 hMod h_step_26427 h_step_6052
  have aux_sym_7634 := h_step_50425 (h_step_34044 h_step_18701) hMod h_step_54009
  have h_step_33213 := h_step_54536 h_step_32179 h_step_12460 h_step_6052 h_step_24226 h_step_54171 h_step_32577 h_step_24049
  have h_step_37224 := h_step_37907 h_step_25942 h_step_24867 h_step_51480
  have h_step_23978 := h_step_13551 h_step_54171 h_step_32577 hMod h_step_54009 h_step_15261 h_step_24049 h_step_24226 aux_sym_7634 h_step_33213 h_step_37224
  have h_step_27543 := h_step_18882 h_step_23978 (h_step_32991 h_step_23787 h_step_6052 h_step_12460 h_step_24226 h_step_54171 h_step_32577 h_step_24049)
  exact ⟨h_step_27543, h_step_30949 h_step_27543⟩

end aux_sym_5167.AuxNs105.aux_sym_66
