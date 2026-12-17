module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

@[expose] public section

namespace AuxNs3019

def auxDef_10457 : Prop :=
  tendstoNhdsFilterDef_2 → auxDef_4690 → auxDef_12938 → auxDef_10607 → auxDef_12976

theorem aux_lem_20572 (hL : tendstoNhdsFilterDef_2) (h : auxDef_10457) :
    auxDef_1506 :=
  fun hC aux_sym_5944 h_step_1583 ↦ h hL hC aux_sym_5944 h_step_1583

end AuxNs3019
