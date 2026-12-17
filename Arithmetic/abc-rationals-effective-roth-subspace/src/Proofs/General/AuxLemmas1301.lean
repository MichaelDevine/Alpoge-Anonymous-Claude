import Proofs.Galois.GaloisNumberFieldPlace7
section

namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191.AuxNs380
def auxDef_7946 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  aux_decl_678 (aux_decl_586 aux_sym_10419 C₃ h_step_4249) C₃ C₇ Cₛ h_step_39155

def auxDef_1348 (aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (h_step_39155 h_step_40388 : ℕ → ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ :=
  aux_sym_3147 (auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155) h_step_40388

theorem aux_lem_17227 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 : ℕ → ℕ}
    (hH : numberFieldPlaceMatrixDef_5 aux_sym_10419) (h_step_3341 : auxDef_2406) (h_step_46538 : auxDef_5200) (h₁ :
        numberFieldPlaceFinsetDef_2) (h₃ : numberFieldPlaceFinrankDef_75 C₃)
    (h₄ : numberFieldPlaceFinrankDef_39 h_step_4249) (hCB : matrixDef_249) (h_step_39252 : matrixDetProdDef_8) (h_step_36136 :
        matrixDetProdDef_6)
    (h_step_38099 : numberFieldLinIndepFinsetDef) (h₇ : numberFieldPlaceFinrankDef_18 C₇) (h_step_2868 : numberFieldSubmoduleDef_4) (hN :
        numberFieldSubmoduleDef_5) (hS : numberFieldFinrankLogDef_18 Cₛ)
    (hP : numberFieldPlaceFinrankDef_83 h_step_39155) : auxDef_8861 (auxDef_7946 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155) :=
  h_step_46538 _ C₃ C₇ Cₛ h_step_39155 h₁ h₃ h₇ h_step_2868 hN hS hP (h_step_3341 aux_sym_10419 C₃ h_step_4249 hH h₃ h₄ hCB h_step_39252 h_step_36136 h_step_38099)

theorem aux_lem_32333 {aux_sym_10419 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_4249 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_39155 h_step_40388 : ℕ → ℕ}
    (hH : numberFieldPlaceMatrixDef_5 aux_sym_10419) (h_step_3341 : auxDef_2406) (h_step_46538 : auxDef_5200) (h₁ :
        numberFieldPlaceFinsetDef_2) (h₃ : numberFieldPlaceFinrankDef_75 C₃)
    (h₄ : numberFieldPlaceFinrankDef_39 h_step_4249) (hCB : matrixDef_249) (h_step_39252 : matrixDetProdDef_8) (h_step_36136 :
        matrixDetProdDef_6)
    (h_step_38099 : numberFieldLinIndepFinsetDef) (h₇ : numberFieldPlaceFinrankDef_18 C₇) (h_step_2868 : numberFieldSubmoduleDef_4) (hN :
        numberFieldSubmoduleDef_5) (hS : numberFieldFinrankLogDef_18 Cₛ)
    (hP : numberFieldPlaceFinrankDef_83 h_step_39155) (hQ : auxDef_12148) (hG : galoisNumberFieldFinrankDef_21 h_step_40388) (hB :
        numberFieldRingHomDef_4)
    (hGH : numberFieldRingHomDef_18) (hT : numberFieldFinrankLogDef_7) : auxDef_3766 (auxDef_1348 aux_sym_10419 C₃ h_step_4249 C₇ Cₛ h_step_39155
        h_step_40388) :=
  hQ _ h_step_40388 (aux_lem_17227 hH h_step_3341 h_step_46538 h₁ h₃ h₄ hCB h_step_39252 h_step_36136 h_step_38099 h₇ h_step_2868 hN hS hP) hG hB hGH hT

end aux_sym_4781.AuxNs4098
