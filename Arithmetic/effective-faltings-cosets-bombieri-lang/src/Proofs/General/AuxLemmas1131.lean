module
public import Proofs.Topology.TendstoNhdsFilter16
public import Proofs.Topology.TendstoNhdsFilter19

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_33165 {c : ℕ → ℕ → ℕ} (hc : finsetProdDef_30 c)
    (h_step_46470 : AuxNs2953) (h_step_7914 : AuxNs2175) (h_step_36126 : AuxNs6122)
    (h_step_45900 : AuxNs5697) (h_step_11312 : finsetCardProdDef_2) (h_step_14236 : AuxNs1554)
    (h_step_41842 : auxDef_14267) (h_step_12912 : primeProdDef_8) (hInv : AuxNs3058)
    (h_step_37760 : auxDef_12844) (h_step_4496 : AuxNs6486)
    (h_step_1731 : auxDef_8196) (h_step_44120 : AuxNs1416) (h_step_3341 : AuxNs6030)
    (h_step_1583 : AuxNs3490) (h_step_3904 : AuxNs2169) (h_step_39220 : auxDef_12182)
    (h_step_12015 : AuxNs5736) (h_step_1523 : AuxNs2433) (h_step_8101 : AuxNs6313)
    (h_step_43893 : AuxNs6507) (h_step_28854 : tendstoNhdsFilterDef_10) :
    tendstoNhdsFilterDef_6 c := by
  have h_step_52641 := h_step_39220 h_step_41842
  have h_step_3142 := h_step_37760 c (h_step_14236 c (h_step_46470 c hc h_step_7914 h_step_36126 h_step_45900 h_step_11312) h_step_41842 h_step_12912 hInv)
  have h_step_39696 := h_step_43893 c (h_step_1523 h_step_12015 h_step_52641) (h_step_8101 c h_step_3142 h_step_3341 h_step_52641 hInv)
    (h_step_3904 h_step_4496 h_step_1731 (h_step_44120 h_step_3341 h_step_1583))
  intro a A hA hAa
  exact h_step_28854 (finsetSumDef_153 A) (finsetSumDef_64 c a) fun j N N' h₁ h₂ => h_step_39696 a A hA hAa j N N' h₁ h₂

end aux_sym_5167.AuxNs3164.AuxNs3439
