module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8

@[expose] public section

namespace AuxNs3019.AuxNs273

open AuxNs3019 aux_sym_4157 NumberField Module Matrix
open scoped MatrixGroups Classical

theorem eq_of_weierstrass_lem_53 {K : Type} [Field K] [CharZero K] {V W : WeierstrassCurve K}
    (hc₄ : V.c₄ ≠ 0) (h_step_48336 : V.c₆ ≠ 0) {C C' : WeierstrassCurve.VariableChange K} (h : C • V = W)
    (h' : C' • V = W) : (C'.u : K) ^ 2 = (C.u : K) ^ 2 ∧ C'.r = C.r := by
  have h_step_27643 : C • V = C' • V := h.trans h'.symm
  have h4 := congrArg WeierstrassCurve.c₄ h_step_27643
  have aux_sym_10106 := congrArg WeierstrassCurve.c₆ h_step_27643
  have h2 := congrArg WeierstrassCurve.b₂ h_step_27643
  simp only [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.variableChange_c₆,
    WeierstrassCurve.variableChange_b₂, Units.val_inv_eq_inv_val] at h4 aux_sym_10106 h2
  have hx0 : ((C.u : K)⁻¹) ≠ 0 := inv_ne_zero C.u.ne_zero
  have hy0 : ((C'.u : K)⁻¹) ≠ 0 := inv_ne_zero C'.u.ne_zero
  have aux_sym_755 : ((C.u : K)⁻¹) ^ 4 = ((C'.u : K)⁻¹) ^ 4 := mul_right_cancel₀ hc₄ h4
  have aux_sym_8197 : ((C.u : K)⁻¹) ^ 6 = ((C'.u : K)⁻¹) ^ 6 := mul_right_cancel₀ h_step_48336 aux_sym_10106
  have e2 : ((C.u : K)⁻¹) ^ 2 = ((C'.u : K)⁻¹) ^ 2 := by
    refine mul_right_cancel₀ (pow_ne_zero 4 hx0) ?_
    calc ((C.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 = ((C.u : K)⁻¹) ^ 6 := by ring
      _ = ((C'.u : K)⁻¹) ^ 6 := aux_sym_8197
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C'.u : K)⁻¹) ^ 4 := by ring
      _ = ((C'.u : K)⁻¹) ^ 2 * ((C.u : K)⁻¹) ^ 4 := by rw [aux_sym_755]
  refine ⟨?_, ?_⟩
  · rw [inv_pow, inv_pow, _root_.inv_inj] at e2
    exact e2.symm
  · rw [e2] at h2
    have hb := mul_left_cancel₀ (pow_ne_zero 2 hy0) h2
    have h12 : (12 : K) ≠ 0 := by norm_num
    exact mul_left_cancel₀ h12 (by linear_combination -hb)

end AuxNs3019.AuxNs273
