module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrixEq17
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrankEq
public import Proofs.Weierstrass.WeierstrassNumberFieldRingHom

@[expose] public section

namespace AuxNs3019

open Module

theorem aux_lem_21581 (h_step_10666 : matrixDetComplexDef_44) (aux_sym_5952 : auxDef_3268) :
    auxDef_3562 := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ h_step_12010 hp h_step_37040 hcong h_step_54397 h_step_34892
  simp only [weierstrassRingHomComplexDef_2, not_forall] at h_step_54397
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := h_step_54397
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have aux_sym_8215 : 5 ≤ p := by omega
  by_cases aux_sym_7610 : weierstrassRingHomComplexDef_4 W₁ σ
  · exact of_weierstrass_number_field_lem_7 hU hF W₁ W₂ hΔ₁ h_step_12010 hp aux_sym_8215 hcong σ hL₁ hL₂ hα hα0 aux_sym_7610
      (h_step_34892 (of_weierstrass_number_field_lem_8 hU hF W₁ hΔ₁ σ aux_sym_7610))
  · exact of_weierstrass_number_field_lem_3 hU hF hS h_step_10666 aux_sym_5952 W₁ W₂ hΔ₁ h_step_12010 hp h_step_37040 hcong σ hL₁ hL₂ hα hα0 aux_sym_7610

end AuxNs3019
