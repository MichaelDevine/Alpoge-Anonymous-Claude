module
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

theorem aux_lem_9960 (hS : AuxNs6815) (hT : auxDef_359)
    (hI : auxDef_13033) (hF : auxDef_5238) (hB : AuxNs4264) (hC : matrixZmodPrimeDef_3)
    (hBD : auxDef_3734) (hCD : auxDef_5655) (hBC : auxDef_10753) (h_step_27643 : auxDef_8113) :
    auxDef_856 := by
  intro h_step_55664 h_step_8232 p _ Λ A hp h_step_23599 h_step_41736 h_step_54498
  have h_step_45528 := hF (hI h_step_55664) (hT h_step_8232 hS)
  rcases h_step_41736 with ⟨ν, hν, rfl⟩ | ⟨J, aux_sym_5952, rfl⟩
  · exact hBC h_step_45528 hB (hBD h_step_8232 hS) p Λ ν hp h_step_23599 hν fun μ hμ h => h_step_54498 μ hμ h
  · exact h_step_27643 h_step_45528 hC (hCD h_step_8232 hS) p Λ J hp h_step_23599 aux_sym_5952

end AuxNs3019.AuxNs6114.AuxNs3489
